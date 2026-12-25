"""Change one executable Lean definition per trial in an isolated temporary file."""
from pathlib import Path
import re
import subprocess

from host_ekubo import require

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "spec" / "HairyCairoSpec" / "Host"

# Stage, semantic obligation, unique source anchor, replacement.
MUTANTS = [
    ("proof", "World.service_sound",
     "(w, [f.caller, addr])", "(w, [addr, f.caller])"),
    ("proof", "Meter.adjust_accounted", "n ≤ m.held", "n ≤ m.held + 1"),
    ("proof", "Result.close_rollback",
     "| _ => prior", "| .panic _ => r.state.world | _ => prior"),
    ("replay", "nested gas mismatch", "callPrice : Nat := 61000", "callPrice : Nat := 60999"),
    ("replay", "ordered frame or effect mismatch", ".panic _ => handle", ".panic _ => !handle"),
    ("proof", "execute_unpaid", "| none => ⟨.panic [outOfGas], s⟩", "| none => ⟨.exhausted, s⟩"),
    ("proof", "execute_unpaid_call", "if handle then execute deployed next f s else",
     "if !handle then execute deployed next f s else"),
    ("replay", "ordered frame or effect mismatch", "0x53797363616c6c206f7574206f6620676173",
     "0x53797363616c6c206f7574206f6620676174"),
    ("replay", "deposit or withdrawal rounding",
     "if roundUp then ceil n d else n / d", "if roundUp then n / d else ceil n d"),
    ("replay", "price, liquidity or growth",
     "q.growth + charge * unit / l", "q.growth + ceil (charge * unit) l"),
    ("replay", "price, liquidity or growth",
     "s - ceil (n * unit) l", "s - n * unit / l"),
]
DECL = re.compile(r"^(?:private )?(?:theorem|def|structure|inductive) (\S+)", re.MULTILINE)
ERROR = re.compile(r"^.*host_trial\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.*)$", re.MULTILINE)


def run(path):
    """Compile the same imports and declarations in every trial, including a clean control."""
    sources = [SPEC / "Semantics.lean", SPEC / "Pool.lean", ROOT / "tools/check_host.lean"]
    source = "import HairyCairoSpec.Felt\nimport Lean.Data.Json\n" + "\n".join(
        line for src in sources for line in src.read_text().splitlines() if not line.startswith("import ")
    )
    trial = path.parent / "host_trial.lean"

    def execute(text):
        trial.write_text(text)
        return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", trial, path],
                              cwd=ROOT / "spec", text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=90)

    baseline = execute(source)
    require(baseline.returncode == 0, f"combined baseline failed {baseline.stdout[:500]}")
    for stage, reason, before, after in MUTANTS:
        require(source.count(before) == 1, f"ambiguous source mutation {before}")
        changed = source.replace(before, after)
        failure = execute(changed)
        errors = ERROR.findall(failure.stdout)
        require(failure.returncode == 1, f"surviving or abnormal mutation {before}")
        if stage == "proof":
            require(bool(errors), f"missing proof rejection {reason}")
            for line, message in errors:
                preceding = "\n".join(changed.splitlines()[:int(line)])
                require(DECL.findall(preceding)[-1] == reason and
                        message.startswith(("unsolved goals", "omega could not prove the goal")),
                        f"wrong proof rejection for {reason} ({failure.stdout[:500]})")
        else:
            require(not errors and "uncaught exception:" in failure.stdout
                    and failure.stdout.strip().endswith(reason),
                    f"wrong replay rejection for {reason} ({failure.stdout[:500]})")
    print(f"Lean rejected {len(MUTANTS)} source mutations at the expected proofs or replay checks.")
