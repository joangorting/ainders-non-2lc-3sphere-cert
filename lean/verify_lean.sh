#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only clean-room Layer 1 Lean 4.36.0 verifier across 3 independent proof kernels in 4 runs:
#   Run 1: lake --wfail build Non2LC3SphereCert
#   Gate 2: Strict #print axioms check (exact 59-theorem coverage, <= {propext, Classical.choice, Quot.sound})
#   Run 2: leanchecker --fresh -v Non2LC3SphereCert
#   Run 3: nanoda_bin (independent Rust kernel)
#   Run 4: con-ron --verified --jobs=2 (independent verified Rust kernel)
# Optionally exports evaluated Lean constants via ExportWitnessData.lean (--export-lean-json <path>).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

check_kernel_counts() {
  local nd_log="$1"
  local na_log="$2"
  local cr_log="$3"
  "$PYTHON_BIN" -O -B - "$nd_log" "$na_log" "$cr_log" << 'PYEOF2'
import re, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

nd = open(sys.argv[1], encoding="utf-8").read()
na = open(sys.argv[2], encoding="utf-8").read()
cr = open(sys.argv[3], encoding="utf-8").read()
m_nd = re.search(r"unique_decls=(\d+), top_level=(\d+), ctors=(\d+), recs=(\d+), quots=(\d+)", nd)
m_na = re.search(r"Checked\s+(\d+)\s+declarations", na)
m_cr = re.search(r"accepted\s+(\d+)\s+declarations", cr)
require(bool(m_nd and m_na and m_cr), f"KERNEL_COUNT_PARSE_ERROR: nd={nd!r}, na={na!r}, cr={cr!r}")
u_decls, top_lvl, ctors, recs, quots = map(int, m_nd.groups())
n_na = int(m_na.group(1))
n_cr = int(m_cr.group(1))
require(n_na == u_decls, f"KERNEL_COUNT_MISMATCH: nanoda ({n_na}) != unique_decls ({u_decls})")
require(n_cr == top_lvl, f"KERNEL_COUNT_MISMATCH: con-ron ({n_cr}) != top_level ({top_lvl})")
require(
    n_na - n_cr == ctors + recs + quots,
    f"KERNEL_COUNT_DECOMPOSITION_MISMATCH: {n_na} - {n_cr} != {ctors}+{recs}+{quots}",
)
print(f"KERNEL_COUNT_DECOMPOSITION_OK: nanoda={n_na}, con-ron={n_cr}, diff={n_na-n_cr} == ctors({ctors}) + recs({recs}) + quots({quots})")
PYEOF2
}

EXPORT_JSON=""
EXPORT_ONLY=0
KEEP_BUILD_DIR=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --check-kernel-counts)
      if [ "$#" -ne 4 ]; then
        echo "Usage: verify_lean.sh --check-kernel-counts <ndjson_log> <nanoda_log> <con_ron_log>" >&2
        exit 1
      fi
      check_kernel_counts "$2" "$3" "$4"
      exit 0
      ;;
    --export-lean-json)
      EXPORT_JSON="$2"
      shift 2
      ;;
    --export-only)
      EXPORT_JSON="$2"
      EXPORT_ONLY=1
      shift 2
      ;;
    --keep-build-dir)
      KEEP_BUILD_DIR="$2"
      shift 2
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 1
      ;;
  esac
done

if [ -n "$KEEP_BUILD_DIR" ]; then
  if [ -e "$KEEP_BUILD_DIR" ] || [ -L "$KEEP_BUILD_DIR" ]; then
    echo "ERROR: --keep-build-dir destination already exists and will not be overwritten or deleted: $KEEP_BUILD_DIR" >&2
    exit 1
  fi
fi

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "$LEAN_TOOLCHAIN_BIN/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$tc/lean" ]; then
    echo "$tc"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain bin directory." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if [ ! -x "$TOOLCHAIN/$bin" ]; then
    echo "ERROR: Missing required toolchain binary: $TOOLCHAIN/$bin" >&2
    exit 1
  fi
done

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/non2lc_3sphere_lean_verify.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

OUT="$TMP_WORK/out"
mkdir -p "$OUT"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"

WORK="$TMP_WORK/lean_proj"
mkdir -p "$WORK/Non2LC3SphereCert"
cp "$SCRIPT_DIR/lean-toolchain" "$WORK/"
cp "$SCRIPT_DIR/lakefile.toml" "$WORK/"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK/"
cp "$SCRIPT_DIR/Non2LC3SphereCert.lean" "$WORK/"
cp "$SCRIPT_DIR/CheckAxioms.lean" "$WORK/"
cp "$SCRIPT_DIR/ExportWitnessData.lean" "$WORK/"
cp "$SCRIPT_DIR"/Non2LC3SphereCert/*.lean "$WORK/Non2LC3SphereCert/"

: > "$OUT/summary.log"

echo "=== [1/5] Run 1 — Official Lean 4.36.0 kernel (lake --wfail build) ==="
EXPECTED_LEAN_VER="$(sed -E 's/^.*:v?([0-9.]+).*$/\1/' "$SCRIPT_DIR/lean-toolchain" | tr -d '[:space:]')"
"$TOOLCHAIN/lean" --version | tee "$OUT/toolchain.log"
echo "  checker binary digests (runtime SHA-256):" | tee -a "$OUT/toolchain.log"
for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  bin_sha="$("$PYTHON_BIN" -O -B -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$TOOLCHAIN/$bin")"
  printf "    %-12s sha256=%s\n" "$bin" "$bin_sha" | tee -a "$OUT/toolchain.log"
done
ACTUAL_LEAN_VER="$(sed -nE 's/^Lean \(version ([^,]+),.*$/\1/p' "$OUT/toolchain.log" | head -n 1)"
if [ "$ACTUAL_LEAN_VER" != "$EXPECTED_LEAN_VER" ]; then
  echo "ERROR: Lean toolchain mismatch! Expected literal version '${EXPECTED_LEAN_VER}', got '${ACTUAL_LEAN_VER}'" >&2
  exit 1
fi
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build Non2LC3SphereCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

if [ -n "$KEEP_BUILD_DIR" ]; then
  if [ -e "$KEEP_BUILD_DIR" ] || [ -L "$KEEP_BUILD_DIR" ]; then
    echo "ERROR: --keep-build-dir destination already exists and will not be overwritten or deleted: $KEEP_BUILD_DIR" >&2
    exit 1
  fi
  cp -R "$WORK" "$KEEP_BUILD_DIR"
fi

if [ -n "$EXPORT_JSON" ]; then
  echo "=== Exporting Lean-evaluated constants via ExportWitnessData.lean ==="
  (cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" --run ExportWitnessData.lean) > "$EXPORT_JSON"
  echo "LEAN_EVAL_EXPORT_OK: wrote $EXPORT_JSON"
  if [ "$EXPORT_ONLY" -eq 1 ]; then
    exit 0
  fi
fi

echo "=== [2/5] Strict axiom allowlist & duplicate/coverage audit (59 headline theorems) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) > "$OUT/axioms.log" 2>&1
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$WORK/CheckAxioms.lean" "$OUT/axioms.log" | tee "$OUT/axioms_check.log"
echo "GATE_2_AXIOM_AUDIT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official kernel replay (leanchecker --fresh -v) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v Non2LC3SphereCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  Non2LC3SphereCert.fin_pigeonhole
  Non2LC3SphereCert.decode_encodeF3Vec
  Non2LC3SphereCert.encode_decodeF3Vec
  Non2LC3SphereCert.f3_pigeonhole
  Non2LC3SphereCert.WalkIn.append
  Non2LC3SphereCert.WalkIn.reverse
  Non2LC3SphereCert.LocalReach.trans
  Non2LC3SphereCert.LocalReach.symm
  Non2LC3SphereCert.LocalReach.mono
  Non2LC3SphereCert.LegalGluing.mono
  Non2LC3SphereCert.closed_walk_transport_id
  Non2LC3SphereCert.tree_gauge_exists
  Non2LC3SphereCert.reachable_insertEdges_of_all_legal
  Non2LC3SphereCert.reachable_subset_of_closed
  Non2LC3SphereCert.stuck_tree_unreachable
  Non2LC3SphereCert.greedyClosure_reachable
  Non2LC3SphereCert.greedyClosure_closed
  Non2LC3SphereCert.greedyClosure_maximal
  Non2LC3SphereCert.tree_completes_iff_greedyClosure_full
  Non2LC3SphereCert.shiftedCocycle_eq_local_diff
  Non2LC3SphereCert.local_reach_transport
  Non2LC3SphereCert.legal_preserves_shifted_zero
  Non2LC3SphereCert.b_zero_on_tref
  Non2LC3SphereCert.not_is2LC_of_f3_certificate
  Non2LC3SphereCert.checkEdgeTree_sound
  Non2LC3SphereCert.checkAllEdges_sound
  Non2LC3SphereCert.checkTrefFrom_sound
  Non2LC3SphereCert.checkMarkedList_sound
  Non2LC3SphereCert.checkPivList_sound
  Non2LC3SphereCert.checkFastF3Cert_sound
  Non2LC3SphereCert.not_is2LC_of_fastCert
  Non2LC3SphereCert.checkTetTree_sound
  Non2LC3SphereCert.checkDualEdgesExact_sound
  Non2LC3SphereCert.replayPachner_sound
  Non2LC3SphereCert.paddingLeafCounterexample_rejected
  Non2LC3SphereCert.solidTorus_verified
  Non2LC3SphereCert.RootedTreeCert.toSpanningTree
  Non2LC3SphereCert.checkRootedTreeB_sound
  Non2LC3SphereCert.c4c6_manifold_s2_links
  Non2LC3SphereCert.c4c6_is_pl_3sphere
  Non2LC3SphereCert.badTree_is_spanning_tree
  Non2LC3SphereCert.goodTree_is_spanning_tree
  Non2LC3SphereCert.checkTreeStuckB_sound
  Non2LC3SphereCert.badTree_no_legal_outside
  Non2LC3SphereCert.badTree_cannot_complete_2LC
  Non2LC3SphereCert.checkScheduleB_sound
  Non2LC3SphereCert.c4c6_is2LC
  Non2LC3SphereCert.s27_complex_eq
  Non2LC3SphereCert.s27_manifold_s2_links
  Non2LC3SphereCert.s27_knot_empty_dist_222
  Non2LC3SphereCert.s27_is_pl_3sphere
  Non2LC3SphereCert.s27_f3_cert_valid
  Non2LC3SphereCert.s27_not_is2LC
  Non2LC3SphereCert.s57_complex_eq
  Non2LC3SphereCert.s57_manifold_s2_links
  Non2LC3SphereCert.s57_knot_empty_dist_222
  Non2LC3SphereCert.s57_is_pl_3sphere
  Non2LC3SphereCert.s57_f3_cert_valid
  Non2LC3SphereCert.s57_not_is2LC
)

echo "=== Exporting declarations via leanexport & checking structural Name-tuple coverage ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" Non2LC3SphereCert -- "${TARGETS[@]}") > "$TMP_WORK/non2lc_3sphere.ndjson"
"$PYTHON_BIN" -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" "$TMP_WORK/non2lc_3sphere.ndjson" "${TARGETS[@]}" | tee "$OUT/ndjson_check.log"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/non2lc_3sphere.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/non2lc_3sphere.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

check_kernel_counts "$OUT/ndjson_check.log" "$OUT/nanoda.log" "$OUT/con_ron.log"

rm -f "$TMP_WORK/non2lc_3sphere.ndjson"

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="
