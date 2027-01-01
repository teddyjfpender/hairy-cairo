//! Reduce a de Bruijn bit scan to one limb. The isolated bit has only
//! 256 possible values. Check the old table for every one of them.
use super::{BigUint, Here, Kernels, Rule, Suggestion, ToPrimitive, Write, bindings, suggestion};

// The lexicographically first order-seven binary de Bruijn sequence.
// Derive the inverse table, so there is no second magic array to maintain.
const SEQUENCE: u128 = 0x0106_1438_9163_4793_2a5c_d9d3_ead7_b77f;

fn inverse() -> Option<[u8; 128]> {
    let mut result = [u8::MAX; 128];
    for power in 0..128u8 {
        let index = (SEQUENCE << power) >> 121;
        let slot = &mut result[usize::try_from(index).ok()?];
        if *slot != u8::MAX {
            return None;
        }
        *slot = power;
    }
    Some(result)
}

fn covers(sequence: &BigUint, table: &[u8]) -> bool {
    table.len() == 256
        && sequence.bits() <= 256
        && (0..=u8::MAX).all(|i| {
            let key = ((sequence << usize::from(i)) >> 248usize) & BigUint::from(255u8);
            key.to_usize().is_some_and(|k| table[k] == i)
        })
}

fn read_table(text: &str) -> Option<Vec<u8>> {
    let raw = text.strip_prefix("[u8;256]=[")?.strip_suffix("];")?;
    raw.trim_end_matches(',').split(',').map(|v| v.parse().ok()).collect()
}

const SCAN: &str = concat!(
    "let($mul,_)=OverflowingMul::overflowing_mul($x&(~$x+1),$seq);",
    "let $index=$mul/$den;*$table.span()[$index.try_into().unwrap()];"
);

impl Kernels {
    pub(super) fn bit_index(&self, here: &Here) -> Option<Suggestion> {
        let f = here.function;
        let tree = here.tree;
        let [arg] = f.params.as_slice() else {
            return None;
        };
        if arg.by_ref || arg.ty != "u256" || f.returns.as_deref() != Some("u8") {
            return None;
        }
        let &[guard, first, division, lookup] = tree.children(tree.child(f.body, "StatementList")?)
        else {
            return None;
        };
        let x = &arg.name;
        if !tree.tokens(guard).starts_with(&format!("assert({x}!=0,")) {
            return None;
        }
        let text = tree.tokens(first) + &tree.tokens(division) + &tree.tokens(lookup) + ";";
        let names = bindings(SCAN, &text)?;
        if names["x"] != x || self.bit(names["den"]) != Some(248) {
            return None;
        }
        let sequence = self.value(names["seq"])?;
        let table = names["table"];
        let prefix = format!("const {table}:");
        let mut definitions =
            (0..tree.len()).filter(|&i| tree.is(i, "ItemConstant")).filter_map(|i| {
                let token = tree.tokens(i);
                token.strip_prefix(&prefix).map(str::to_owned)
            });
        if !covers(&sequence, &read_table(&definitions.next()?)?) || definitions.next().is_some() {
            return None;
        }
        let indent = tree.indent(first);
        let mut entries = String::new();
        for row in inverse()?.chunks(16) {
            let line = row.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
            write!(entries, "\n{indent}    {line},").ok()?;
        }
        let code = format!(
            "const HC_INDEX: [u8; 128] = [{entries}
{indent}];
{indent}let (hc_word, hc_offset): (u128, u8) = if {x}.low == 0 {{
{indent}    ({x}.high, 128)
{indent}}} else {{
{indent}    ({x}.low, 0)
{indent}}};
{indent}let hc_bit = hc_word & (~hc_word + 1);
{indent}let (_, hc_low) = core::integer::u128_wide_mul(hc_bit, {SEQUENCE:#x});
{indent}hc_offset + *HC_INDEX.span().at((hc_low / {:#x}).try_into().unwrap())",
            1u128 << 121
        );
        let range = (tree.range(first).0, tree.range(lookup).1);
        let mut s = suggestion(
            here,
            "bit-index",
            first,
            Rule::All(vec![range]),
            vec![here.edit(range, code)],
        );
        s.title = "Index the lowest set bit in one u128 limb".into();
        s.reason="The first nonzero limb determines the answer. All isolated bit positions map to their indices in the source and replacement tables.".into();
        s.assumes="Core wrapping multiplication, integer bit operations and the matched table and constants. Check name resolution and the zero panic.".into();
        Some(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_isolated_bit_maps_to_its_index() {
        let table = inverse().unwrap();
        for i in 0..=255u8 {
            let key = (SEQUENCE << (i % 128)) >> 121;
            assert_eq!((i & 128) + table[usize::try_from(key).unwrap()], i);
        }
        assert!(!covers(&BigUint::from(1u8), &[0; 256]));
        assert!(!covers(&BigUint::from(1u8), &[0; 128]));
    }
}
