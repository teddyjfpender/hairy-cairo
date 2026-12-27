//! Runs one function of a program with the words of a CASM artifact, for `hc run`.
//!
//! Arguments and results are written as in Cairo. The Sierra program gives their types. Names of
//! fields and variants are not part of Sierra, so a struct shows its values in order, and an enum
//! that is not of the core library shows the number of the variant.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context, Result, anyhow, bail, ensure};
use cairo_lang_casm::hints::{CoreHint, CoreHintBase, Hint};
use cairo_lang_runnable_utils::builder::RunnableBuilder;
use cairo_lang_runner::casm_run::run_function;
use cairo_lang_runner::{
    Arg, CairoHintProcessor, PreparedStarknetContext, RunResultValue, SierraCasmRunner,
    initialize_vm,
};
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{ConcreteTypeLongId, Function, GenericArg, Program};
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_vm::Felt252;
use num_bigint::{BigInt, BigUint, Sign};
use serde::Serialize;

use crate::run::{CasmProgram, Ended, Limits, finish, prepare_call};

/// The first word of a panic with a text (`core::byte_array::BYTE_ARRAY_MAGIC`).
const TEXT: &str = "1997209042069643135709344952807065910992472029923670688473712229447419591075";
/// The word of the instruction `ret`.
const RET: u64 = 0x208b_7fff_7fff_7ffe;
/// Types that the entry code fills in.
const IMPLICIT: [&str; 11] = [
    "RangeCheck",
    "RangeCheck96",
    "Bitwise",
    "Pedersen",
    "Poseidon",
    "EcOp",
    "SegmentArena",
    "GasBuiltin",
    "System",
    "AddMod",
    "MulMod",
];

/// What to run.
#[derive(Debug, Clone)]
pub struct Request {
    /// A function by its full name, or by the last parts of it.
    pub entry: Option<String>,
    /// One Cairo value for each parameter.
    pub args: Vec<String>,
    /// Gas for the call. `None` for a program without a gas counter.
    pub gas: Option<usize>,
    pub max_steps: usize,
}

/// How the call ended.
#[derive(Debug, Clone, Serialize)]
pub struct Answer {
    /// The full name of the function.
    pub function: String,
    /// `returned`, `panicked` or `stopped`, or `usage` for a wrong function or value.
    pub result: &'static str,
    /// The result, the panic or the error of the VM, for people.
    pub text: String,
    /// The cells of the result or of the panic data.
    pub values: Vec<String>,
    pub steps: Option<u64>,
    /// Gas that the call used, with its fixed cost.
    pub gas: Option<String>,
    /// The functions that a panic went through, the inner one first. Empty without a panic.
    pub raised: Vec<String>,
}

/// Runs the function in the official VM. Upstream lowers the Sierra too, but only for the code
/// before and after the call.
pub fn call(program: &Program, casm: &CasmProgram, request: &Request) -> Result<Answer> {
    let types = Types::new(program)?;
    let mut answer = Answer {
        function: String::new(),
        result: "usage",
        text: String::new(),
        values: Vec::new(),
        steps: None,
        gas: None,
        raised: Vec::new(),
    };
    let chosen = types.choose(request.entry.as_deref()).and_then(|function| {
        let (ty, args) = (types.result(function)?, types.arguments(function, &request.args)?);
        Ok((function, ty, args))
    });
    let (function, ty, args) = match chosen {
        Ok(chosen) => chosen,
        Err(why) => {
            answer.text = format!("{why:#}");
            return Ok(answer);
        }
    };
    answer.function = function.id.to_string();
    let config = request.gas.map(|_| MetadataComputationConfig::default());
    let runner = SierraCasmRunner::new(program.clone(), config, OrderedHashMap::default(), None)?;
    let limits = Limits { gas: request.gas, steps: request.max_steps };
    let (processor, prepared) =
        match prepare_call(&runner, function, program, casm, args.clone(), &limits) {
            Ok((processor, prepared, _)) => (processor, prepared),
            Err(e) if format!("{e:#}").contains("Not enough gas to call") => {
                let need = runner.initial_required_gas(function).unwrap_or_default();
                let name = &answer.function;
                answer.text = format!(
                    "{name} needs at least {need} gas before it starts. Use --available-gas"
                );
                return Ok(answer);
            }
            Err(e) => return Err(e),
        };
    answer.result = "stopped";
    let result = match finish(&runner, function, processor, prepared) {
        Ended::Returned(result) => result,
        Ended::VmError(why) => {
            answer.text = format!("the Cairo VM stopped: {why}");
            return Ok(answer);
        }
        Ended::StepLimit => {
            answer.text = format!("it did not end within {} steps", request.max_steps);
            return Ok(answer);
        }
        Ended::RunnerPanic => bail!("the official runner could not read the result"),
    };
    answer.steps = Some(u64::try_from(result.used_resources.basic_resources.n_steps)?);
    if let (Some(before), Some(after)) = (request.gas, &result.gas_counter) {
        answer.gas = Some((BigInt::from(before) - after.to_bigint()).to_string());
    }
    let (ended, text, values) = match &result.value {
        RunResultValue::Success(values) => {
            let text = ty.map(|ty| types.show(ty, values, &result.memory)).transpose()?;
            ("returned", text.unwrap_or_else(|| "()".to_owned()), values)
        }
        RunResultValue::Panic(values) => ("panicked", panic_text(values), values),
    };
    (answer.result, answer.text) = (ended, text);
    if ended == "panicked" {
        let (processor, prepared, header) =
            prepare_call(&runner, function, program, casm, args, &limits)?;
        answer.raised = types.raised(processor, prepared, header, limits.gas)?;
    }
    answer.values = values.iter().map(ToString::to_string).collect();
    Ok(answer)
}

/// The words of a panic: one text, or numbers and short strings.
fn panic_text(values: &[Felt252]) -> String {
    if let [magic, rest @ ..] = values
        && magic.to_string() == TEXT
        && let Some(text) = panic_bytes(rest)
    {
        return quoted(&text, '"');
    }
    let words: Vec<_> = values.iter().map(word).collect();
    words.join(", ")
}

/// A serialized `ByteArray`: the number of full words, these words, the last word and its length.
fn panic_bytes(data: &[Felt252]) -> Option<Vec<u8>> {
    let (count, rest) = data.split_first()?;
    let count = usize::try_from(count.to_biguint()).ok()?;
    let (words, last) = rest.split_at_checked(count)?;
    let [pending, len] = last else { return None };
    text(words, pending, len)
}

fn text(words: &[Felt252], pending: &Felt252, len: &Felt252) -> Option<Vec<u8>> {
    let len = usize::try_from(len.to_biguint()).ok().filter(|n| *n < 32)?;
    let mut bytes = Vec::new();
    for (word, len) in words.iter().map(|w| (w, 31)).chain([(pending, len)]) {
        let digits = word.to_bytes_be();
        bytes.extend_from_slice(&digits[32 - len..]);
    }
    Some(bytes)
}

/// The literal of Cairo for these bytes. A byte that no literal can have is shown as `\xff`, too.
fn quoted(bytes: &[u8], quote: char) -> String {
    let mut out = String::from(quote);
    for &byte in bytes {
        match char::from(byte) {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote || c == '\\' => out.extend(['\\', c]),
            c @ ' '..='~' => out.push(c),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push(quote);
    out
}

/// A felt as a short string if it looks like one.
fn word(value: &Felt252) -> String {
    let bytes = value.to_biguint().to_bytes_be();
    let printable = bytes.iter().all(|b| (0x20..0x7f).contains(b));
    if bytes.len() > 1 && printable { quoted(&bytes, '\'') } else { value.to_string() }
}

/// `core::array::Array::<core::integer::u32>` becomes `Array<u32>`.
fn short(name: &str) -> String {
    let mut out = String::new();
    let mut part = String::new();
    let last =
        |part: &str| part.trim_end_matches("::").rsplit("::").next().unwrap_or_default().to_owned();
    for c in name.chars() {
        if "<>,()[]@; ".contains(c) {
            out.push_str(&last(&part));
            part.clear();
            out.push(c);
        } else {
            part.push(c);
        }
    }
    out + &last(&part)
}

/// A value as the user wrote it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Written {
    Number(BigInt),
    Text(String),
    Bool(bool),
    List(Vec<Written>),
    Tuple(Vec<Written>),
}

struct Parser<'a> {
    rest: &'a str,
}

impl Parser<'_> {
    fn parse(text: &str) -> Result<Written> {
        let mut parser = Parser { rest: text };
        let value = parser.value().with_context(|| {
            format!("cannot read the argument {text}. Write a value as in Cairo, like 7, true, 'abc' or [1, 2]")
        })?;
        parser.skip();
        ensure!(parser.rest.is_empty(), "cannot read `{}` in the argument {text}", parser.rest);
        Ok(value)
    }

    fn skip(&mut self) {
        self.rest = self.rest.trim_start();
    }

    fn eat(&mut self, c: char) -> bool {
        self.skip();
        let rest = self.rest.strip_prefix(c);
        self.rest = rest.unwrap_or(self.rest);
        rest.is_some()
    }

    /// The text of a literal behind its first quote, with the meaning that the official compiler gives it
    /// (`cairo-lang-syntax`, `string_value`): the same library decodes the escapes.
    fn quoted(&mut self, quote: char) -> Result<String> {
        let mut escaped = false;
        let end = self.rest.find(|c| {
            let ends = c == quote && !escaped;
            escaped = c == '\\' && !escaped;
            ends
        });
        let (inside, rest) = self.rest.split_at(end.context("a quote is not closed")?);
        self.rest = &rest[quote.len_utf8()..];
        let text = unescaper::unescape(inside).map_err(|e| {
            anyhow!("{quote}{inside}{quote} has an escape that Cairo does not have ({e}). Write \\\\ for a backslash")
        })?;
        ensure!(text.is_ascii(), "{quote}{inside}{quote} has a character that is not ASCII");
        Ok(text)
    }

    fn items(&mut self, close: char) -> Result<Vec<Written>> {
        let mut items = Vec::new();
        while !self.eat(close) {
            ensure!(items.is_empty() || self.eat(','), "expected `,` or `{close}`");
            if self.eat(close) {
                break;
            }
            items.push(self.value()?);
        }
        Ok(items)
    }

    fn value(&mut self) -> Result<Written> {
        for (open, close) in [('[', ']'), ('(', ')')] {
            if self.eat(open) {
                let items = self.items(close)?;
                return Ok(if open == '[' { Written::List(items) } else { Written::Tuple(items) });
            }
        }
        if self.eat('\'') {
            // As in Cairo, a short string is another way to write a number.
            let text = self.quoted('\'')?;
            return Ok(Written::Number(BigInt::from_bytes_be(Sign::Plus, text.as_bytes())));
        }
        if self.eat('"') {
            return Ok(Written::Text(self.quoted('"')?));
        }
        let end = self.rest.find([',', ')', ']', ' ']).unwrap_or(self.rest.len());
        let (token, rest) = self.rest.split_at(end);
        self.rest = rest;
        match token {
            "true" => return Ok(Written::Bool(true)),
            "false" => return Ok(Written::Bool(false)),
            _ => {}
        }
        let digits = token.replace('_', "");
        let (sign, digits) = match digits.strip_prefix('-') {
            Some(digits) => (Sign::Minus, digits),
            None => (Sign::Plus, digits.as_str()),
        };
        let (radix, digits) = [("0x", 16), ("0o", 8), ("0b", 2)]
            .into_iter()
            .find_map(|(prefix, radix)| Some((radix, digits.strip_prefix(prefix)?)))
            .unwrap_or((10, digits));
        let plain = digits.starts_with(|c: char| c.is_ascii_hexdigit());
        let number = plain.then(|| BigUint::parse_bytes(digits.as_bytes(), radix)).flatten();
        Ok(Written::Number(BigInt::from_biguint(sign, number.context("expected a value")?)))
    }
}

struct Types<'a> {
    program: &'a Program,
    long: BTreeMap<u64, &'a ConcreteTypeLongId>,
    sizes: BTreeMap<u64, usize>,
}

impl<'a> Types<'a> {
    fn new(program: &'a Program) -> Result<Self> {
        let sizes = crate::certificate::v1::type_sizes(program)?;
        let sizes = sizes.as_object().context("no type sizes")?.iter().map(|(id, size)| {
            let size = size.as_u64().context("a size is no number")?;
            Ok((id.parse()?, usize::try_from(size)?))
        });
        Ok(Self {
            program,
            long: program.type_declarations.iter().map(|d| (d.id.id, &d.long_id)).collect(),
            sizes: sizes.collect::<Result<_>>()?,
        })
    }

    fn long(&self, ty: &ConcreteTypeId) -> Result<&'a ConcreteTypeLongId> {
        self.long.get(&ty.id).copied().with_context(|| format!("no declaration of type {ty}"))
    }

    fn generic(&self, ty: &ConcreteTypeId) -> Result<&'a str> {
        Ok(self.long(ty)?.generic_id.0.as_str())
    }

    fn size(&self, ty: &ConcreteTypeId) -> Result<usize> {
        self.sizes.get(&ty.id).copied().with_context(|| format!("type {ty} has no size"))
    }

    /// The types in the declaration: members, variants or the one inner type.
    fn inner(&self, ty: &ConcreteTypeId) -> Result<Vec<&'a ConcreteTypeId>> {
        let args = self.long(ty)?.generic_args.iter();
        Ok(args.filter_map(|a| if let GenericArg::Type(t) = a { Some(t) } else { None }).collect())
    }

    fn only(&self, ty: &ConcreteTypeId) -> Result<&'a ConcreteTypeId> {
        self.inner(ty)?.first().copied().with_context(|| format!("type {ty} has no inner type"))
    }

    /// The name of a struct or an enum in Cairo.
    fn user(&self, ty: &ConcreteTypeId) -> Result<&'a str> {
        match self.long(ty)?.generic_args.first() {
            Some(GenericArg::UserType(name)) => {
                Ok(name.debug_name.as_ref().map_or("a type without a name", |n| n.as_str()))
            }
            _ => Ok(""),
        }
    }

    fn name(&self, ty: &ConcreteTypeId) -> String {
        let found = || -> Result<String> {
            let long = self.long(ty)?;
            Ok(match long.generic_id.0.as_str() {
                "Struct" if self.user(ty)?.starts_with("Tuple") => {
                    let types: Vec<_> = self.inner(ty)?.into_iter().map(|t| self.name(t)).collect();
                    format!("({}{})", types.join(", "), if types.len() == 1 { "," } else { "" })
                }
                "Struct" | "Enum" => short(self.user(ty)?),
                "Snapshot" => format!("@{}", self.name(self.only(ty)?)),
                other => {
                    let args: Vec<_> = long
                        .generic_args
                        .iter()
                        .map(|a| match a {
                            GenericArg::Type(t) => self.name(t),
                            other => other.to_string(),
                        })
                        .collect();
                    if args.is_empty() {
                        other.to_owned()
                    } else {
                        format!("{other}<{}>", args.join(", "))
                    }
                }
            })
        };
        found().unwrap_or_else(|_| ty.to_string())
    }

    fn parameters(&self, function: &'a Function) -> Result<Vec<&'a ConcreteTypeId>> {
        let mut out = Vec::new();
        for ty in &function.signature.param_types {
            if !IMPLICIT.contains(&self.generic(ty)?) {
                out.push(ty);
            }
        }
        Ok(out)
    }

    /// `bank::pay(Array<u32>, bool)`.
    fn heading(&self, function: &'a Function) -> String {
        let types = self.parameters(function).unwrap_or_default();
        let types: Vec<_> = types.into_iter().map(|t| self.name(t)).collect();
        format!("{}({})", function.id, types.join(", "))
    }

    /// Find the function. Without a name it is `main`, or the only function of the user.
    fn choose(&self, entry: Option<&str>) -> Result<&'a Function> {
        let all: Vec<_> = self.program.funcs.iter().map(|f| (f.id.to_string(), f)).collect();
        // Library code, loops and methods, and what the plugin of a contract makes.
        let made = |name: &str| {
            name.contains("::__wrapper__") || name.ends_with("::unsafe_new_contract_state")
        };
        let contract = all.iter().any(|(name, _)| made(name));
        let own: Vec<_> = all
            .iter()
            .filter(|(name, _)| !name.starts_with("core::") && !name.contains('{') && !made(name))
            .collect();
        let ends = |wanted: &str| -> Vec<_> {
            let suffix = format!("::{wanted}");
            all.iter().filter(|(name, _)| name == wanted || name.ends_with(&suffix)).collect()
        };
        let found = match entry {
            Some(wanted) => match all.iter().find(|(name, _)| name == wanted) {
                Some(exact) => vec![exact],
                None => ends(wanted),
            },
            None => match ends("main") {
                main if main.is_empty() => own.clone(),
                main => main,
            },
        };
        if contract && entry.is_none() {
            bail!(
                "hc run does not call contracts. Test them with snforge or a devnet. For a function \
                 outside the contract, give --entry"
            );
        }
        if let [(_, function)] = found[..] {
            return Ok(function);
        }
        let several = !found.is_empty();
        let shown = if several { found } else { own };
        let list: Vec<_> = shown.iter().map(|(_, f)| format!("\n  {}", self.heading(f))).collect();
        let problem = match (entry, several) {
            (Some(wanted), true) => format!("more than one function has the name {wanted}"),
            (Some(wanted), false) => format!("no function has the name {wanted}"),
            (None, _) => "the program has no function main".to_owned(),
        };
        bail!("{problem}. Choose one with --entry:{}", list.concat())
    }

    fn arguments(&self, function: &'a Function, texts: &[String]) -> Result<Vec<Arg>> {
        let types = self.parameters(function)?;
        let count = types.len();
        let word = if count == 1 { "argument" } else { "arguments" };
        let heading = self.heading(function);
        ensure!(count == texts.len(), "{heading} takes {count} {word}, not {}", texts.len());
        let mut out = Vec::new();
        for (ty, text) in types.into_iter().zip(texts) {
            let value = Parser::parse(text)?;
            let cells = self.argument(ty, &value);
            out.extend(cells.with_context(|| format!("the argument {text}"))?);
        }
        Ok(out)
    }

    /// The least and the greatest value of a type of one cell.
    fn range(&self, ty: &ConcreteTypeId) -> Result<Option<(BigInt, BigInt)>> {
        let long = self.long(ty)?;
        let below = |bits: u32| (BigInt::ZERO, (BigInt::from(1) << bits) - 1);
        let name = long.generic_id.0.as_str();
        Ok(match name {
            "felt252" => {
                let last = Felt252::MAX.to_bigint();
                Some((-last.clone(), last))
            }
            "bytes31" => Some(below(248)),
            "ContractAddress" | "ClassHash" | "StorageAddress" => Some(below(251)),
            "BoundedInt" => match &long.generic_args[..] {
                [GenericArg::Value(low), GenericArg::Value(high)] => {
                    Some((low.clone(), high.clone()))
                }
                _ => None,
            },
            _ => {
                let bits = name.get(1..).and_then(|n| n.parse::<u32>().ok());
                match (name.chars().next(), bits) {
                    (Some('u'), Some(bits)) => Some(below(bits)),
                    (Some('i'), Some(bits)) => {
                        let half = BigInt::from(1) << (bits - 1);
                        Some((-half.clone(), half - 1))
                    }
                    _ => None,
                }
            }
        })
    }

    /// The cells of an argument. CASM does not check what a caller passes, so this does.
    fn argument(&self, ty: &ConcreteTypeId, value: &Written) -> Result<Vec<Arg>> {
        let wrong = || anyhow!("does not fit the type {}", self.name(ty));
        let one = |n: &BigInt| vec![Arg::Value(Felt252::from(n))];
        match (self.generic(ty)?, value) {
            ("Snapshot", _) => self.argument(self.only(ty)?, value),
            ("NonZero", _) => {
                let cells = self.argument(self.only(ty)?, value)?;
                let zero = |cell: &Arg| matches!(cell, Arg::Value(n) if *n == Felt252::ZERO);
                ensure!(!cells.iter().all(zero), "is zero, and the type is {}", self.name(ty));
                Ok(cells)
            }
            ("Array", Written::List(items)) => {
                let inner = self.only(ty)?;
                let cells: Vec<_> =
                    items.iter().map(|v| self.argument(inner, v)).collect::<Result<_>>()?;
                Ok(vec![Arg::Array(cells.concat())])
            }
            ("Enum", Written::Bool(b)) if self.user(ty)? == "core::bool" => {
                Ok(one(&BigInt::from(u8::from(*b))))
            }
            ("Enum", _) if self.user(ty)? == "core::bool" => Err(wrong()),
            ("Struct", _) => self.structure(ty, value),
            (_, Written::Number(n)) => match self.range(ty)? {
                Some((low, high)) if *n >= low && *n <= high => Ok(one(n)),
                Some((low, high)) => {
                    bail!("does not fit the type {}, from {low} to {high}", self.name(ty))
                }
                None => bail!("hc run cannot pass a value of the type {}", self.name(ty)),
            },
            ("Array", _) => Err(wrong()),
            _ if self.range(ty)?.is_some() => Err(wrong()),
            _ => bail!("hc run cannot pass a value of the type {}", self.name(ty)),
        }
    }

    fn structure(&self, ty: &ConcreteTypeId, value: &Written) -> Result<Vec<Arg>> {
        let members = self.inner(ty)?;
        match (self.user(ty)?, value) {
            (name, _) if name.starts_with("core::array::Span::<") => {
                self.argument(members[0], value)
            }
            ("core::integer::u256", Written::Number(n)) => {
                let fits = n.sign() != Sign::Minus && n.bits() <= 256;
                ensure!(fits, "does not fit the type u256");
                let half = BigInt::from(1) << 128_u32;
                Ok([n % &half, n / &half].iter().map(|n| Arg::Value(Felt252::from(n))).collect())
            }
            ("core::byte_array::ByteArray", Written::Text(text)) => {
                let number = |bytes: &[u8]| Arg::Value(Felt252::from_bytes_be_slice(bytes));
                let words = text.as_bytes().chunks_exact(31);
                let last = words.remainder();
                let len = Arg::Value(Felt252::from(last.len()));
                Ok(vec![Arg::Array(words.map(number).collect()), number(last), len])
            }
            (_, Written::Tuple(items)) if items.len() == members.len() => {
                let cells: Vec<_> = members
                    .into_iter()
                    .zip(items)
                    .map(|(t, v)| self.argument(t, v))
                    .collect::<Result<_>>()?;
                Ok(cells.concat())
            }
            _ => {
                let types: Vec<_> = members.into_iter().map(|t| self.name(t)).collect();
                bail!(
                    "does not fit the type {}. Write its values in order, as ({})",
                    self.name(ty),
                    types.join(", ")
                )
            }
        }
    }

    /// The type of the result, if there is one. A `ref` parameter is another result in Sierra, and the
    /// official runner cannot read two.
    fn result(&self, function: &'a Function) -> Result<Option<&'a ConcreteTypeId>> {
        let mut types = Vec::new();
        for ty in &function.signature.ret_types {
            if !IMPLICIT.contains(&self.generic(ty)?) {
                types.push(ty);
            }
        }
        if let [ty] = types[..]
            && self.is_panic_result(ty)?
        {
            types = self.inner(self.only(ty)?)?;
        }
        ensure!(
            types.len() < 2,
            "hc run cannot call {}, because it has a `ref` parameter. Write a function that calls it, \
             and run that one",
            function.id
        );
        Ok(types.pop())
    }

    fn show(
        &self,
        ty: &ConcreteTypeId,
        cells: &[Felt252],
        memory: &[Option<Felt252>],
    ) -> Result<String> {
        ensure!(cells.len() == self.size(ty)?, "a value of {ty} has another size");
        let at = |start: usize, len: usize| -> Result<Vec<Felt252>> {
            let cells = memory.get(start..start + len).context("a pointer leaves the memory")?;
            cells.iter().map(|c| c.context("a pointer leads to an empty cell")).collect()
        };
        let address = |cell: &Felt252| {
            usize::try_from(cell.to_biguint()).map_err(|_| anyhow!("a pointer is too large"))
        };
        Ok(match self.generic(ty)? {
            "Snapshot" | "NonZero" => self.show(self.only(ty)?, cells, memory)?,
            "Array" => {
                let inner = self.only(ty)?;
                let (start, end) = (address(&cells[0])?, address(&cells[1])?);
                let size = self.size(inner)?;
                let all = at(start, end.checked_sub(start).context("an array ends too early")?)?;
                let count = all.len().checked_div(size).unwrap_or(0);
                let items: Vec<_> = (0..count)
                    .map(|n| self.show(inner, &all[n * size..(n + 1) * size], memory))
                    .collect::<Result<_>>()?;
                format!("[{}]", items.join(", "))
            }
            "Nullable" if cells[0] == Felt252::ZERO => "null".to_owned(),
            "Box" | "Nullable" => {
                let inner = self.only(ty)?;
                let target = at(address(&cells[0])?, self.size(inner)?)?;
                self.show(inner, &target, memory)?
            }
            "Struct" => self.show_struct(ty, cells, memory)?,
            "Enum" => self.show_enum(ty, cells, memory)?,
            "bytes31" | "ContractAddress" | "ClassHash" | "StorageAddress" => {
                format!("{:#x}", cells[0])
            }
            "felt252" => cells[0].to_string(),
            other => match self.range(ty)? {
                Some((low, _)) if low.sign() == Sign::Minus => signed(&cells[0]).to_string(),
                Some(_) => cells[0].to_string(),
                None => format!("a value of {other}"),
            },
        })
    }

    /// The functions that a panic left, the inner one first. The program runs once more for that. Cairo
    /// cannot catch a panic, so every function that returns one passes it on. This run prints nothing,
    /// because the first one has printed everything.
    fn raised(
        &self,
        mut processor: CairoHintProcessor<'_>,
        mut prepared: PreparedStarknetContext,
        header: usize,
        gas: Option<usize>,
    ) -> Result<Vec<String>> {
        let prints = |code: &String| {
            let hint = processor.string_to_hint.get(code);
            matches!(hint, Some(Hint::Core(CoreHintBase::Core(CoreHint::DebugPrint { .. }))))
        };
        for hints in prepared.hints_dict.values_mut() {
            hints.retain(|hint| !prints(&hint.code));
        }
        let length = prepared.bytecode.len();
        let run = run_function(
            prepared.bytecode.iter(),
            prepared.builtins,
            |vm| initialize_vm(vm, length),
            &mut processor,
            prepared.hints_dict,
        )
        .map_err(|e| anyhow!("the second run for the place of the panic failed: {e}"))?;
        let config = gas.map(|_| MetadataComputationConfig::default());
        let builder = RunnableBuilder::new(self.program.clone(), config)?;
        let places = &builder.casm_program().debug_info.sierra_statement_info;
        // The program is loaded at address 1.
        let mut starts = Vec::new();
        for function in &self.program.funcs {
            let place = places.get(function.entry_point.0).context("a function has no code")?;
            let last = function.signature.ret_types.last();
            let panics = last.map(|ty| self.is_panic_result(ty)).transpose()?.unwrap_or(false);
            let size = last.filter(|_| panics).map(|ty| self.size(ty)).transpose()?;
            starts.push((1 + header + place.start_offset, function, size));
        }
        starts.sort_by_key(|(at, ..)| *at);
        let ret = Felt252::from(RET);
        let mut out = Vec::new();
        for step in &run.relocated_trace {
            if run.memory.get(step.pc) != Some(&Some(ret)) {
                continue;
            }
            let next = starts.partition_point(|(at, ..)| *at <= step.pc);
            let Some((_, function, Some(size))) = next.checked_sub(1).map(|n| &starts[n]) else {
                continue;
            };
            let variant = step.ap.checked_sub(*size).and_then(|at| run.memory.get(at));
            if variant == Some(&Some(Felt252::ONE)) {
                let name = function.id.to_string();
                if out.last() != Some(&name) {
                    out.push(name);
                }
            }
        }
        Ok(out)
    }

    fn is_panic_result(&self, ty: &ConcreteTypeId) -> Result<bool> {
        Ok(self.generic(ty)? == "Enum" && self.user(ty)?.starts_with("core::panics::PanicResult::"))
    }

    /// The members of a struct or a tuple.
    fn members(
        &self,
        ty: &ConcreteTypeId,
        cells: &[Felt252],
        memory: &[Option<Felt252>],
    ) -> Result<Vec<String>> {
        let mut at = 0;
        let mut out = Vec::new();
        for member in self.inner(ty)? {
            let size = self.size(member)?;
            out.push(self.show(member, &cells[at..at + size], memory)?);
            at += size;
        }
        Ok(out)
    }

    fn show_struct(
        &self,
        ty: &ConcreteTypeId,
        cells: &[Felt252],
        memory: &[Option<Felt252>],
    ) -> Result<String> {
        let name = self.user(ty)?;
        if name == "core::integer::u256" {
            return Ok((cells[0].to_biguint() + (cells[1].to_biguint() << 128_u32)).to_string());
        }
        if name == "core::byte_array::ByteArray" {
            let start = usize::try_from(cells[0].to_biguint())?;
            let end = usize::try_from(cells[1].to_biguint())?;
            let words = memory.get(start..end).context("a pointer leaves the memory")?;
            let words: Option<Vec<Felt252>> = words.iter().copied().collect();
            let text = words.and_then(|words| text(&words, &cells[2], &cells[3]));
            return Ok(quoted(&text.context("a ByteArray is not valid")?, '"'));
        }
        let members = self.members(ty, cells, memory)?;
        if name.starts_with("core::array::Span::<") {
            return Ok(members.concat());
        }
        let comma = if members.len() == 1 && name.starts_with("Tuple") { "," } else { "" };
        let label = if name.starts_with("Tuple") { String::new() } else { short(name) };
        Ok(format!("{label}({}{comma})", members.join(", ")))
    }

    fn show_enum(
        &self,
        ty: &ConcreteTypeId,
        cells: &[Felt252],
        memory: &[Option<Felt252>],
    ) -> Result<String> {
        let variants = self.inner(ty)?;
        let count = variants.len();
        let selector = usize::try_from(cells[0].to_biguint())?;
        // `get_variant_selector` of upstream: with more variants it is the length of a jump.
        let index =
            if count <= 2 { Some(selector) } else { count.checked_sub(selector.div_ceil(2)) };
        let index = index.filter(|n| *n < count).context("an enum has no such variant")?;
        let name = self.user(ty)?;
        let payload = variants[index];
        // The value is at the end, after padding.
        let inside = self.show(payload, &cells[cells.len() - self.size(payload)?..], memory)?;
        let known = |names: [&str; 2]| names[index].to_owned();
        let label = if name == "core::bool" {
            return Ok(known(["false", "true"]));
        } else if name.starts_with("core::option::Option::<") {
            known(["Some", "None"])
        } else if name.starts_with("core::result::Result::<") {
            known(["Ok", "Err"])
        } else {
            format!("{} variant {index}", short(name))
        };
        // An error is often a short text. The number stays, because a number can look like a text.
        if label == "Err" && self.generic(payload)? == "felt252" {
            let text = word(cells.last().context("an error has no value")?);
            if text.starts_with('\'') {
                return Ok(format!("{label}({inside}, as text {text})"));
            }
        }
        Ok(match inside.as_str() {
            "()" => label,
            tuple if tuple.starts_with('(') => format!("{label}{tuple}"),
            value => format!("{label}({value})"),
        })
    }
}

/// A felt that stands for a small negative number.
fn signed(value: &Felt252) -> BigInt {
    let n = value.to_bigint();
    let prime = Felt252::MAX.to_bigint() + 1;
    if &n * 2 > prime { n - prime } else { n }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(n: i64) -> Written {
        Written::Number(n.into())
    }

    #[test]
    fn values_are_written_as_in_cairo() {
        let read = |text| Parser::parse(text).expect("a value");
        assert_eq!(read("1_000"), number(1000));
        assert_eq!(read(" -0x10 "), number(-16));
        assert_eq!(read("0o17"), number(15));
        assert_eq!(read("0b1_01"), number(5));
        assert_eq!(read("'a b'"), number(0x61_20_62));
        assert_eq!(read(r"'a\n'"), number(0x61_0a));
        assert_eq!(read(r"'\''"), number(0x27));
        assert_eq!(
            read(r"['\\', '\x41', '\101']"),
            Written::List([0x5c, 0x41, 0x41].map(number).into())
        );
        assert_eq!(read(r#""a\"\u{41}\u0042""#), Written::Text("a\"AB".into()));
        assert_eq!(read("\"x, y\""), Written::Text("x, y".into()));
        assert_eq!(read("[]"), Written::List(vec![]));
        let pair = Written::Tuple(vec![number(1), Written::Bool(true)]);
        assert_eq!(read("[(1, true),]"), Written::List(vec![pair]));
        for bad in [
            "",
            "x",
            "1 2",
            "[1",
            "[1 2]",
            "'a",
            "-",
            "0x",
            "+1",
            "--1",
            "[,1]",
            "0b2",
            "0o8",
            r"'a\'",
            r"'\q'",
            r"'\x'",
            "\"é\"",
            r"'\xe9'",
            r"'\u{110000}'",
        ] {
            assert!(Parser::parse(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_panic_shows_its_words() {
        let felt = |text: &str| Felt252::from_bytes_be_slice(text.as_bytes());
        assert_eq!(panic_text(&[felt("u8_add Overflow")]), "'u8_add Overflow'");
        assert_eq!(panic_text(&[Felt252::from(7), felt("ab")]), "7, 'ab'");
        let magic = Felt252::from_dec_str(TEXT).expect("a felt");
        let words = [magic, Felt252::ZERO, felt("no \"x\""), Felt252::from(6)];
        assert_eq!(panic_text(&words), "\"no \\\"x\\\"\"");
        assert_eq!(panic_text(&[felt("it's \\")]), r"'it\'s \\'");
        // What is shown is what a user can give again.
        let bytes: Vec<u8> = (0..128).collect();
        for quote in ['"', '\''] {
            let shown = quoted(&bytes, quote);
            let mut parser = Parser { rest: &shown[1..] };
            assert_eq!(parser.quoted(quote).expect("a literal").as_bytes(), bytes);
        }
        // Data that only starts like a text is shown as it is.
        assert!(panic_text(&words[..3]).starts_with(TEXT));
    }

    #[test]
    fn names_are_shown_without_modules() {
        assert_eq!(short("core::array::Span::<core::integer::u32>"), "Span<u32>");
        assert_eq!(short("Tuple<a::b::P, core::felt252>"), "Tuple<P, felt252>");
        assert_eq!(signed(&(Felt252::ZERO - Felt252::from(3))), BigInt::from(-3));
    }
}
