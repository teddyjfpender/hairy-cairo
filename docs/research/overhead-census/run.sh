#!/usr/bin/env bash
# Reproduce docs/research/overhead-census/census.json from scratch.
#   WORK=<scratch dir> CAIRO0_VENV=<venv with cairo-lang 0.14.0.1> docs/research/overhead-census/run.sh
# Needs the corelib cache from `make setup`. Every number in overhead-census.md comes from here.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
: "${WORK:?set WORK to a scratch directory}"
: "${CAIRO0_VENV:?set CAIRO0_VENV to a venv with cairo-lang (python) 0.14.0.1}"
mkdir -p "$WORK/raw" "$WORK/raw-nogas"
(cd "$ROOT/rs" && CARGO_TARGET_DIR="$WORK/target" cargo build --offline --release -p hc-oracle --bin hc-census)
CENSUS="$WORK/target/release/hc-census"
for dir in "$ROOT"/conformance/corpus/*/ "$ROOT"/bench/programs/*/ "$ROOT"/docs/research/overhead-census/programs/*/; do
  name=$(basename "$dir")
  "$CENSUS" "$dir/program.cairo" > "$WORK/raw/$name.json"
  "$CENSUS" --no-auto-gas "$dir/program.cairo" > "$WORK/raw-nogas/$name.json"
done
TMPDIR="$WORK" "$CAIRO0_VENV/bin/python" -I "$ROOT/docs/research/overhead-census/cairo0/run_cairo0.py" \
  "$ROOT/docs/research/overhead-census/cairo0" "$WORK/cairo0.json"
cp "$WORK/cairo0.json" "$ROOT/docs/research/overhead-census/cairo0/results.json"
python3 -I "$ROOT/docs/research/overhead-census/classify.py" "$WORK/raw" "$WORK/raw-nogas" \
  "$WORK/cairo0.json" "$ROOT/docs/research/overhead-census/census.json"
