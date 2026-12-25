#!/bin/bash
# Build and test the Linux archive of `make dist` in containers.
#
# NOBODY HAS RUN THIS SCRIPT YET. No container runtime was running when it was written. Until it has
# passed, Linux is untested, and no Linux archive may be published.
#
# Usage: tools/dist_linux.sh      (needs a running Docker or a compatible `docker` command, and network access)
#
# The first container has the pinned toolchains. It clones this checkout, so only committed files count, and
# runs `make dist`. The second one has no toolchain and tests the finished archive again. It needs
# Python for the test itself, and Perl for the command `shasum` of the guide. The result is in
# build/dist-linux. It needs a glibc as new as the one of the image, 2.39.
set -euo pipefail

cd "$(dirname "$0")/.."
image=ubuntu:24.04
commit=$(git rev-parse --verify HEAD)
[ -z "$(git status --porcelain)" ] || { echo "error: the checkout has changes" >&2; exit 2; }
docker info > /dev/null 2>&1 || { echo "error: no container runtime is running" >&2; exit 2; }
mkdir -p build/dist-linux

docker build -t hairy-cairo-dist - <<END
FROM $image
RUN apt-get update && apt-get install -y --no-install-recommends \
      build-essential ca-certificates curl git libffi-dev libgmp-dev libncurses-dev perl python3 xz-utils zlib1g-dev
RUN useradd --create-home --home-dir /builder builder
USER builder
ENV PATH=/builder/.cargo/bin:/builder/.ghcup/bin:/builder/.elan/bin:/usr/bin:/bin
RUN curl --proto '=https' -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none \
 && rustup toolchain install 1.96.0 --profile minimal --component clippy,rustfmt
RUN curl --proto '=https' -sSf https://get-ghcup.haskell.org | BOOTSTRAP_HASKELL_NONINTERACTIVE=1 BOOTSTRAP_HASKELL_MINIMAL=1 sh \
 && ghcup install ghc 9.6.6 && ghcup install cabal 3.16.1.0 --set
RUN curl --proto '=https' -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none \
 && elan toolchain install leanprover/lean4:v4.37.1
END

docker run --rm -v "$PWD:/source:ro" -v "$PWD/build/dist-linux:/out" hairy-cairo-dist bash -euc "
  git config --global --add safe.directory '*'
  git clone --no-local /source ~/hairy-cairo
  cd ~/hairy-cairo
  git checkout --detach $commit
  make dist ${JOBS:+JOBS=$JOBS}
  cp build/dist/*.tar.gz build/dist/*.sha256 /out/"

docker run --rm -v "$PWD:/source:ro" -v "$PWD/build/dist-linux:/out:ro" "$image" bash -euc "
  apt-get update > /dev/null && apt-get install -y --no-install-recommends ca-certificates perl python3 > /dev/null
  python3 -I /source/tools/check_dist.py /out/*.tar.gz"
echo "The archive for commit $commit is in build/dist-linux."
