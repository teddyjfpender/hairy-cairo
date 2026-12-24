#!/bin/bash
# make_kit.sh WORKTREE: install the tools of a clean commit for the next user of the loop.
# Copy it into the state directory of the loop, next to queue.sh.
set -eu
here=$(cd "$(dirname "$0")" && pwd); tree=$1
[ -z "$(git -C "$tree" status --porcelain)" ] || { echo "the worktree is not clean"; exit 2; }
commit=$(git -C "$tree" rev-parse --short=10 HEAD); kit="$here/kit/$commit"
mkdir -p "$here/kit"
if [ ! -e "$kit/OK" ]; then
  "$here/queue.sh" short make -C "$tree" install PREFIX="$kit" JOBS=2 OFFLINE=1
  git -C "$tree" archive "$commit" README.md docs | tar -x -C "$kit"
  touch "$kit/OK"
fi
printf 'commit %s\nbin %s/bin\ndocs %s/README.md and %s/docs\n' "$commit" "$kit" "$kit" "$kit" > "$here/kit/READY.$$"
mv "$here/kit/READY.$$" "$here/kit/READY"
cat "$here/kit/READY"
