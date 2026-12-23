#!/bin/bash
# Print the spike's Asm (out/spike.asm.json, the interchange list enc_AProgram writes; the names
# in out/spike.names.json) as assembly through the bridge, assemble and link it with CompCert's
# runtime, run it: all in the clight-bridge container (Linux x86-64).
set -euo pipefail
pilot=/Users/alix/Documents/work/synthesis/aeneas/build/clight-pilot
cd "$pilot/out"
docker run --rm --platform linux/amd64 -v "$pilot/out:/work" clight-bridge bash -lc '
  set -euo pipefail
  # the interchange file: the header the bridge checks, the program
  python3 - <<PY
import json
program = json.load(open("spike.asm.json"))
json.dump({"format": "compcert4lean-prototype-v3", "target": "x86_64-linux-sysv-O0", "program": program}, open("spike.bridge.json", "w"))
names = json.load(open("spike.names.json"))
req = {"operation": "print_named", "root": "/home/coq/CompCert", "input": "/work/spike.bridge.json",
       "names": names, "default_declarations": True, "output": "/work/spike.s"}
open("spike.request.json", "w").write(json.dumps(req) + "\n")
PY
  "$BRIDGE" < spike.request.json; echo
  gcc -no-pie -o spike-x86 spike.s -L/home/coq/CompCert/runtime -lcompcert
  ./spike-x86; echo "spike-x86 exit: $?"
'
