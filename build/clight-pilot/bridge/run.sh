#!/bin/bash
# Print the Asm of a generated program (out/NAME.asm.json, the interchange list enc_AProgram
# writes; the names in out/NAME.names.json; NAME defaults to spike) as assembly through the
# bridge, assemble and link it with CompCert's runtime, run it (the `main` returns the number of
# failed checks): all in the clight-bridge container (Linux x86-64).
set -euo pipefail
pilot=/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot
name=${1:-spike}
cd "$pilot/out"
docker run --rm --platform linux/amd64 -v "$pilot/out:/work" -e NAME="$name" clight-bridge bash -lc '
  set -euo pipefail
  cd /work
  # the interchange file: the header the bridge checks, the program
  python3 - <<PY
import json
import os
name = os.environ["NAME"]
program = json.load(open(name + ".asm.json"))
json.dump({"format": "compcert4lean-prototype-v3", "target": "x86_64-linux-sysv-O0", "program": program}, open(name + ".bridge.json", "w"))
names = json.load(open(name + ".names.json"))
req = {"operation": "print_named", "root": "/home/coq/CompCert", "input": "/work/" + name + ".bridge.json",
       "names": names, "default_declarations": True, "output": "/work/" + name + ".s"}
open(name + ".request.json", "w").write(json.dumps(req) + "\n")
PY
  "$BRIDGE" < "$NAME.request.json"; echo
  gcc -no-pie -o "$NAME-x86" "$NAME.s" -L/home/coq/CompCert/runtime -lcompcert
  "./$NAME-x86" && echo "$NAME-x86: exit 0 (all checks pass)" || echo "$NAME-x86: exit $? (failures)"
'
