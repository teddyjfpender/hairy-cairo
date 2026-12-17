#!/usr/bin/env bash
# Reproduce docs/research/cairo0-gap/{bench-census.json,shapes.json,c0-stronger.json,gap.json}.
#   WORK=<scratch dir> CAIRO0_VENV=<venv with cairo-lang (python) 0.14.0.1> docs/research/cairo0-gap/run.sh
# CAIRO0_VENV is the venv root (its bin/python is used), e.g. <scratch>/venv-cairo0/env.
# Inputs: bench/cairo0/modern/*.cairo (profiled by hc-census, both gas arms),
# bench/cairo0/results.json (the Cairo 0 baseline suite), shapes/*.cairo (target CASM shapes).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
HERE="$ROOT/docs/research/cairo0-gap"
: "${WORK:?set WORK to a scratch directory}"
: "${CAIRO0_VENV:?set CAIRO0_VENV to a venv with cairo-lang (python) 0.14.0.1}"
mkdir -p "$WORK/raw" "$WORK/raw-nogas"
(cd "$ROOT/rs" && CARGO_TARGET_DIR="$WORK/target" cargo build --offline --release -p hc-oracle --bin hc-census)
CENSUS="$WORK/target/release/hc-census"
for f in "$ROOT"/bench/cairo0/modern/*.cairo; do
  name=$(basename "$f" .cairo)
  "$CENSUS" "$f" > "$WORK/raw/$name.json"
  "$CENSUS" --no-auto-gas "$f" > "$WORK/raw-nogas/$name.json"
done
echo '{"programs":{}}' > "$WORK/no-cairo0.json"
python3 -I "$ROOT/docs/research/overhead-census/classify.py" "$WORK/raw" "$WORK/raw-nogas" \
  "$WORK/no-cairo0.json" "$HERE/bench-census.json"
{
  echo '{'
  first=1
  for f in "$HERE"/shapes/*.cairo; do
    name=$(basename "$f" .cairo)
    [ $first -eq 1 ] || echo ','
    first=0
    printf '"%s": ' "$name"
    "$CAIRO0_VENV/bin/python" -I "$ROOT/bench/cairo0/c0_run.py" "$f"
  done
  echo '}'
} > "$WORK/shapes.json"
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); json.dump(d, open(sys.argv[2],"w"), indent=1, sort_keys=True)' \
  "$WORK/shapes.json" "$HERE/shapes.json"
# Stronger (non-unrolled) Cairo 0 references found in review; see cairo0-gap.md §3.2.
{
  echo '{'
  first=1
  for f in "$HERE"/c0-stronger/*.cairo; do
    name=$(basename "$f" .cairo)
    [ $first -eq 1 ] || echo ','
    first=0
    printf '"%s": ' "$name"
    "$CAIRO0_VENV/bin/python" -I "$ROOT/bench/cairo0/c0_run.py" "$f"
  done
  echo '}'
} > "$WORK/c0-stronger.json"
python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); json.dump(d, open(sys.argv[2],"w"), indent=1, sort_keys=True)' \
  "$WORK/c0-stronger.json" "$HERE/c0-stronger.json"
python3 -I "$HERE/gap.py" "$ROOT/bench/cairo0/results.json" "$HERE/bench-census.json" "$HERE/shapes.json" > "$HERE/gap.json"
