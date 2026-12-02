#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")/.." && pwd)"

gcc -O2 -Wall -Wextra -std=c99 -c "$DIR/c/hpst.c" -o "$DIR/c/hpst.o"
gcc -O2 -Wall -Wextra -std=c99 -c "$DIR/c/sg_mcmc.c" -o "$DIR/c/sg_mcmc.o"
ar rcs "$DIR/c/libsg_mcmc.a" "$DIR/c/sg_mcmc.o" "$DIR/c/hpst.o"
gcc -O2 -Wall -Wextra -std=c99 "$DIR/c/cli.c" "$DIR/c/sg_mcmc.o" "$DIR/c/hpst.o" -o "$DIR/c/sg_mcmc" -lm

python3 "$DIR/test/cross_test.py"
