#!/usr/bin/env bash
# second_kernel.sh name... : take each claim in Optima.lean, the definitions it uses and everything it rests on
# (Mathlib included), and check it again from nothing with nanoda, a type checker for Lean written in Rust that
# shares no code with Lean's kernel. It stops with an error if an axiom beyond the standard three is used.
# `leanexport` and `nanoda_bin` come with the Lean toolchain named in lean-toolchain. Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p out
bin="$(lake env lean --print-prefix)/bin"
defs=$(sed -n 's/^theorem \(def_[a-z]*\).*/Optima.\1/p' Optima.lean)
for n in "$@"; do
  case "$n" in Theory.*) mod=Theory; full=$n; use="Packing.Fits Packing.box Packing.cir Packing.octagon Packing.hexagon Packing.dom Theory.def_rect";; *) mod=Optima; full=Optima.$n; use=$defs;; esac
  # shellcheck disable=SC2086
  lake env "$bin/leanexport" $mod -- "$full" $use > "out/$n.export"
  python3 - "$n" "$full" $use <<'P'
import json, os, sys
n, full, defs = sys.argv[1], sys.argv[2], sys.argv[3:]
assert defs
json.dump({"export_file_path": os.path.abspath(f"out/{n}.export"), "use_stdin": False,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
 "num_threads": int(os.environ.get("KERNEL_THREADS", "1")), "nat_extension": True, "string_extension": True, "pp_declars": [full]+defs,
 "print_success_message": True, "pp_to_stdout": True}, open(f"out/{n}.json", "w"))
P
  "$bin/nanoda_bin" "out/$n.json" | tee "out/$n.txt"
  grep -q 'declarations with no errors' "out/$n.txt"
  rm "out/$n.export"
done
