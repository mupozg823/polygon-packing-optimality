#!/usr/bin/env bash
# second_kernel.sh name... : export each theorem with everything it rests on (Mathlib included) and check it
# again from nothing with nanoda, a type checker for Lean written in Rust that shares no code with Lean's kernel.
# It stops with an error if an axiom beyond the standard three is used. Run `lake build` first.
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p out
for n in "$@"; do
  if [ -f "Pack2/D_$n.lean" ]; then mod="Pack2.D_$n"; thm="Packing.D_$n.main"; else mod="PackAudit.C_$n"; thm="Packing.C_$n.main"; fi
  lake env leanexport "$mod" -- "$thm" > "out/$n.export"
  python3 - "$n" "$thm" <<'P'
import json, os, sys
n, thm = sys.argv[1:]
json.dump({"export_file_path": os.path.abspath(f"out/{n}.export"), "use_stdin": False,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
 "num_threads": 1, "nat_extension": True, "string_extension": True, "pp_declars": [thm],
 "print_success_message": True, "pp_to_stdout": True}, open(f"out/{n}.json", "w"))
P
  lake env nanoda_bin "out/$n.json" | tee "out/$n.txt"
  grep -q 'declarations with no errors' "out/$n.txt"
  rm "out/$n.export"
done
