#!/bin/sh
# The C route of a generated program: compile out/NAME.c with the system compiler, run it (the
# `main` of the harness returns the number of failed checks).
set -e
cd "$(dirname "$0")/out"
cc -std=c11 -Wall -Wno-unused-variable -Wno-unused-but-set-variable -Wno-parentheses-equality \
  -o "$1-cc" "$1.c"
"./$1-cc" && echo "$1-cc: exit 0 (all checks pass)" || echo "$1-cc: exit $? (failures)"
