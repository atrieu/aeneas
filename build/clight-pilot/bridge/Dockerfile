# syntax=docker/dockerfile:1
# The OCaml bridge of compcert4lean (Asm interchange JSON -> assembly text through CompCert's
# printer), Linux x86-64 in a container (Docker Desktop runs it under Rosetta on this machine).
# The base image brings Coq 8.20.1 (CompCert 3.17 accepts 8.15-9.1), OCaml 4.14.2, gcc, python3.
# Build: docker build --platform linux/amd64 -t clight-bridge .   (CompCert's proofs: long)
# Use: run.sh (prints out/spike.asm.json as assembly, links it with CompCert's runtime, runs it)
FROM --platform=linux/amd64 coqorg/coq:8.20.1-ocaml-4.14.2-flambda

# CompCert 3.17 at the revision compcert4lean pins; compcert4lean at the pilot's pin
ARG COMPCERT_REV=7b1f02b09954b9b916eb2a91d283c9b5355bf172
ARG C4L_REV=0dff26a436fd09fb6a4d3c448785bb47061c5bbd

# menhir: CompCert's parser generator; menhirLib: linked by the bridge
RUN opam install -y menhir

# CompCert built for x86-64 Linux: the proofs, the extraction, ccomp, the runtime, tools/modorder
RUN git clone https://github.com/AbsInt/CompCert.git && cd CompCert && git checkout $COMPCERT_REV \
    && ./configure x86_64-linux && make -j4 all

# the bridge links CompCert's driver, which reads compcert.ini (as scripts/prototype.py sets it)
ENV COMPCERT_CONFIG=/home/coq/CompCert/compcert.ini

# compcert4lean's bridge sources, compiled against CompCert's OCaml objects as scripts/prototype.py does
RUN git clone https://github.com/fanlong/compcert4lean.git && cd compcert4lean && git checkout $C4L_REV
RUN set -e; cd compcert4lean; mkdir -p .lake/build/bridge; \
    cp bridge/primitives.ml bridge/codecs.ml bridge/bridge.ml .lake/build/bridge/; cd .lake/build/bridge; \
    root=/home/coq/CompCert; \
    objs=$(cd $root && tools/modorder .depend.extr driver/CommonOptions.cmx driver/Frontend.cmx backend/PrintAsm.cmx x86/Asmexpand.cmx); \
    incs=""; for d in extraction lib common x86 backend cfrontend cparser driver export debug; do incs="$incs -I $root/$d"; done; \
    objpaths=""; for o in $objs; do objpaths="$objpaths $root/$o"; done; \
    ocamlfind ocamlopt -package yojson,zarith,menhirLib,str,unix -linkpkg $incs $objpaths primitives.ml codecs.ml bridge.ml -o bridge; \
    ./bridge --test-builtin-placement

ENV COMPCERT4LEAN_COMPCERT_ROOT=/home/coq/CompCert
ENV BRIDGE=/home/coq/compcert4lean/.lake/build/bridge/bridge
WORKDIR /work
