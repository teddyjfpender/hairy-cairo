"""Generate small, independently kernel-checked Payment proof modules.

The only variable inputs are trees of natural numbers. Text from class
files, external users or compiler processes is never pasted into Lean.
The search coordinates partitions. Every claimed edge and exit still
has to reduce to the original predicates in the kernel.
"""
from __future__ import annotations

import json

PREFIX = "MeteredPaymentKernel"
ROUTES = ("init", "success", "wrong", "funds", "overflow", "allowance", "balances")
GOALS = (("Read", "Entries.getGoal", 116), ("Create", "Entries.createGoal", 183), ("Debit", "goal", 0))
TAGS = ("lit", "copy", "load", "sum", "plus", "scale")


def numbers(line):
    data = json.loads(line)

    def natural_tree(value):
        if type(value) is list:
            for item in value:
                natural_tree(item)
        elif type(value) is not int or value < 0:
            raise ValueError("expected only natural-number proof data")

    natural_tree(data)
    return data


def module(imports, body, *, section="", depth=8192):
    dependencies = "".join(f"import {PREFIX}{name}\n" for name in imports)
    namespace = PREFIX + (f".{section}" if section else "")
    return f"""{dependencies}open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment MeteredPayment.Progress MeteredPayment.Original {PREFIX}
namespace {namespace}
set_option maxRecDepth {depth}
{body}
end {namespace}
"""


def image(words):
    """The final rfl proves equality even for unvisited words."""
    pages = []

    def page(xs):
        if len(xs) <= 32:
            body = ".leaf [" + ",".join(f"Felt.ofNat {x}" for x in xs) + "]"
        else:
            mid = len(xs) // 2
            body = f".fork {mid} {page(xs[:mid])} {page(xs[mid:])}"
        name = f"page{len(pages)}"
        pages.append(f"private def {name} : Index := {body}")
        return name

    root = page(words)
    return module(["Index"], "\n".join(pages) + f"""
def indexed : Index := {root}
theorem wellFormed : indexed.good := by decide +kernel
theorem unchanged : indexed.values = contract.code.toList := by rfl
theorem indexedAt (i : Nat) : indexed.atPC i = contract.code.toList[i]? := by
  rw [lookup indexed wellFormed,unchanged]
#print axioms wellFormed
#print axioms unchanged
#print axioms indexedAt
""", depth=16384)


def window(route, start, count):
    """Limit the lifetime of kernel reductions with explicit checkpoints."""
    lines = [f"theorem part_{route}_{start} : segment .{route} {start} {count} := by"]
    for pos in range(0, count, 5):
        left = count - pos
        if left > 5:
            lines += [f"  refine concatenate (n:=5) (m:={left-5}) ?_ ?_",
                      "  · rw [segment]", "    decide +kernel"]
        else:
            lines += ["  rw [segment]", "  decide +kernel"]
    return "\n".join(lines) + f"\n#print axioms part_{route}_{start}\n"


def paths(lengths):
    imports, body = [], []
    for route, steps in zip(ROUTES, lengths, strict=True):
        body.append(f"private theorem cpu_{route} : cpu .{route} contract := by\n  apply checkedPath")
        for start in range(0, steps, 30):
            count = min(30, steps - start)
            name = f"Path{route.capitalize()}{start}"
            imports.append(name)
            yield name, module(["CPU"], window(route, start, count))
            if steps == start + count:
                body.append(f"  exact part_{route}_{start}")
            else:
                body.append(f"  refine concatenate (i:={start}) (n:={count}) (m:={steps-start-count}) "
                            f"part_{route}_{start} ?_")
        body.append(f"""
private theorem confirms_{route} : confirms contract .{route} :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨by decide +kernel,fits_all .{route}⟩,decide_eq_true (seen_all .{route})⟩,cpu_{route}⟩
""")
    in_order = ",".join("confirms_" + route for route in ROUTES)
    body.append(f"""theorem constructed : Progress.supported contract := by
  simp only [Progress.supported,paths,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨{in_order},trivial⟩
#print axioms constructed""")
    yield "Paths", module(imports, "\n".join(body))


def split(tree, top):
    """Cut before a successful return so the long membership check is separate."""
    def final(node):
        state, children = node
        return not children and state[1] == top

    if final(tree):
        return 1, [], True
    depth = count = 0
    layer = [tree]
    while layer and count + len(layer) <= 18 and not any(map(final, layer)):
        depth += 1
        count += len(layer)
        layer = [child for _, children in layer for child in children]
    return depth, layer, False


def partition(tree, top):
    blocks = []

    def visit(root, fuel, parent):
        index = len(blocks)
        depth, frontier, terminal = split(root, top)
        if not 0 < depth <= fuel:
            raise ValueError("invalid symbolic frontier")
        blocks.append(None)
        kids = [visit(leaf, fuel - depth, index) for leaf in frontier]
        blocks[index] = (root[0], parent, fuel, depth, kids, terminal)
        return index

    visit(tree, 256, None)
    return blocks


def snapshot(state, parent, blocks):
    """Share the unchanged tail of the symbolic stack between cut points."""
    pc, ap, fp, calls, facts = state
    rest = ""
    if parent is not None:
        prior = blocks[parent][0][-1]
        n = len(facts) - len(prior)
        if n < 0 or facts[n:] != prior:
            raise ValueError("inconsistent symbolic facts")
        facts = facts[:n]
        rest = f" ++ v{parent}.fs"
    stack = ", ".join(f"({x},{y})" for x, y in calls)
    rows = ", ".join("." + TAGS[tag] + " " + " ".join(map(str, args)) for tag, *args in facts)
    return f"⟨{pc},{ap},{fp},[{stack}],[{rows}]{rest}⟩"


def leaf(i, target, facts, obligations):
    """Use checked indices for the final subset tests instead of quadratic searches."""
    common, left, right = obligations
    if all(f in facts for f in left):
        side, selected, which = "left", left, "inl"
    else:
        side, selected, which = "right", right, "inr"

    def positions(rows):
        return [facts.index(fact) for fact in rows]

    return f"""
private theorem required{i} : takeFacts v{i}.fs {positions(common)} = {target}.common := by decide +kernel
private theorem side{i} : takeFacts v{i}.fs {positions(selected)} = {target}.{side} := by decide +kernel

theorem proof{i} : traverse {target} 1 v{i} = some [] :=
  terminal rfl (inclusion required{i}) (.{which} (inclusion side{i})) (by decide +kernel)
"""


def link(i, target, fuel, depth, kids):
    """Pass indices explicitly so elaboration never unfolds a complete subtree."""
    left = fuel - depth
    below = f"(nil (t:={target}) (n:={left}))"
    state_names = []
    for k in reversed(kids):
        below = (f"(join (t:={target}) (n:={left}) (r:=v{k}) (rs:=[{','.join(state_names)}]) "
                 f"slice{k} {below})")
        state_names.insert(0, f"v{k}")
    return (f"private theorem slice{i} : v{i}.Valid contract {target} {fuel} :=\n"
            f"  resolve (t:={target}) (s:=v{i}) (k:={depth}) (n:={left}) "
            f"(kids:=[{','.join(state_names)}]) proof{i} {below}\n")


JOIN = """
private theorem nil {t : Flow.Goal} {n : Nat} : AllValid t n [] := by simp [AllValid]
private theorem join {t : Flow.Goal} {n : Nat} {r : MeteredPaymentKernel.State}
    {rs : List MeteredPaymentKernel.State}
    (h : r.Valid contract t n) (hs : AllValid t n rs) : AllValid t n (r::rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | later
  · exact h
  · exact hs x later
"""


def flow(label, target, pc, data):
    top, obligations, tree = data
    blocks = partition(tree, top)
    states, proofs, links, modules = [], [], [], []
    for i, (state, parent, fuel, depth, kids, terminal) in enumerate(blocks):
        value = snapshot(state, parent, blocks)
        states.append(f"def v{i} : MeteredPaymentKernel.State := {value}")
        links.append(link(i, target, fuel, depth, kids))
        names = ",".join(f"v{k}" for k in kids)
        if terminal:
            proof = leaf(i, target, state[-1], obligations)
        else:
            proof = f"theorem proof{i} : traverse {target} {depth} v{i} = some [{names}] := by decide +kernel"
        proofs.append((terminal, proof + f"\n#print axioms proof{i}\n"))
    root = label + "Input"
    yield root, "import MeteredPaymentEntryFacts\n" + module(["Exit"], "\n".join(states), section=label)
    batch = []
    for i, (terminal, proof) in enumerate(proofs):
        batch.append(proof)
        if terminal or len(batch) == 4 or i+1 == len(proofs) or proofs[i+1][0]:
            name = label + "Cut" + str(i)
            modules.append(name)
            yield name, module([root], "\n".join(batch), section=label)
            batch = []
    final = JOIN + "\n".join(reversed(links)) + (
        f"theorem good : (Flow.prove contract {target} 256 {pc} 7 7 [] []).isSome := slice0\n"
        "#print axioms good\n")
    yield label, module(modules, final, section=label)
