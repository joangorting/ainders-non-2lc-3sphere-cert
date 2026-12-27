#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline:
#   0. Pre-run MANIFEST.sha256 LF-only framing, symlink/FIFO/permission/inventory
#      verification (ignoring top-level .git/ for public git clones; accepting
#      standard 0644/0664 and 0755/0775 modes while rejecting world-writable or
#      special mode bits), optional EXPECTED_MANIFEST_SHA256 anchor check
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified)
#               + real Lean-evaluated constant export via ExportWitnessData.lean
#   2. Layer 2: Dual independent zero-float exact verifiers + Lean-evaluated sync
#               (a) Standalone C++17 verifier (-O3 == ASan/UBSan == receipts/verifiers/cpp17_summary.json)
#               (b) Independent pure Python stdlib verifier (== receipts/verifiers/python_summary.json)
#   3. Layer 3: Adversarial tamper, manifest security, and deep text/PDF hygiene suite
#               (executed under BOTH `python3` and `python3 -O -B`)
#   4. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning check
#   5. Post-run MANIFEST.sha256 integrity & INIT == FINAL continuity check
set -euo pipefail
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/.local/bin/python3" ]; then
  PY="$HOME/.local/bin/python3"
else
  PY="python3"
fi

resolve_bin() {
  local env_val="$1"
  local name="$2"
  if [ -n "$env_val" ] && [ -x "$env_val" ]; then
    echo "$env_val"
    return 0
  fi
  if command -v "$name" >/dev/null 2>&1; then
    command -v "$name"
    return 0
  fi
  if [ -x "$HOME/.local/bin/$name" ]; then
    echo "$HOME/.local/bin/$name"
    return 0
  fi
  echo "ERROR: Could not locate required binary: $name" >&2
  exit 1
}

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++17 compiler (clang++ or g++)." >&2
  exit 1
}

verify_manifest() {
  local stage="$1"
  "$PY" -O -B - "$ROOT" "$stage" << 'PYEOF'
import hashlib, os, re, stat, sys

root = sys.argv[1]
stage = sys.argv[2]
manifest_path = os.path.join(root, "MANIFEST.sha256")

def require(cond, msg):
    if not cond:
        raise RuntimeError(f"[{stage}] {msg}")

lst_m = os.lstat(manifest_path)
require(stat.S_ISREG(lst_m.st_mode) and not stat.S_ISLNK(lst_m.st_mode), "MANIFEST.sha256 is not a regular file")
require((lst_m.st_mode & 0o002) == 0, f"MANIFEST.sha256 has world-writable mode {oct(lst_m.st_mode)}")
require((lst_m.st_mode & 0o7000) == 0, f"MANIFEST.sha256 has special mode bits {oct(lst_m.st_mode)}")

raw_m = open(manifest_path, "rb").read()
require(b"\r" not in raw_m, "MANIFEST.sha256 must use LF-only framing")
require(raw_m.endswith(b"\n"), "MANIFEST.sha256 must end with LF")
manifest_sha = hashlib.sha256(raw_m).hexdigest()

expected_anchor = os.environ.get("EXPECTED_MANIFEST_SHA256")
if expected_anchor is not None:
    require(re.fullmatch(r"[0-9a-f]{64}", expected_anchor) is not None,
            f"Malformed EXPECTED_MANIFEST_SHA256={expected_anchor!r}")
    require(manifest_sha == expected_anchor,
            f"EXPECTED_MANIFEST_SHA256 mismatch: expected {expected_anchor}, got {manifest_sha}")

expected_files = {}
for lineno, line in enumerate(raw_m.decode("utf-8").splitlines(), start=1):
    m = re.fullmatch(r"([0-9a-f]{64})  ([^\s]+)", line)
    require(m is not None, f"Malformed MANIFEST line {lineno}: {line!r}")
    digest, rel = m.groups()
    require(not rel.startswith("/") and ".." not in rel.split("/") and rel != "MANIFEST.sha256",
            f"Unsafe relative path in MANIFEST: {rel!r}")
    require(rel not in expected_files, f"Duplicate MANIFEST entry: {rel!r}")
    expected_files[rel] = digest

# Walk actual tree strictly (ignoring top-level .git/ so public git clones pass out of the box;
# rejecting symlinks, FIFOs, world-writable modes, special mode bits, and extra/missing files).
actual_files = set()
for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
    rel_dir = os.path.relpath(dirpath, root)
    if rel_dir == "." and ".git" in dirnames:
        dirnames.remove(".git")
    dirnames.sort()
    filenames.sort()
    st_d = os.lstat(dirpath)
    require(stat.S_ISDIR(st_d.st_mode) and not stat.S_ISLNK(st_d.st_mode), f"Non-directory / symlink dir: {rel_dir}")
    require((st_d.st_mode & 0o002) == 0, f"World-writable dir permission on {rel_dir}: {oct(st_d.st_mode)}")
    require((st_d.st_mode & 0o7000) == 0, f"Special mode bits rejected on dir {rel_dir}: {oct(st_d.st_mode)}")
    for dname in dirnames:
        full_d = os.path.join(dirpath, dname)
        st_sub = os.lstat(full_d)
        require(not stat.S_ISLNK(st_sub.st_mode), f"Symlink directory rejected: {os.path.relpath(full_d, root)}")
        require((st_sub.st_mode & 0o7000) == 0, f"Special mode bits rejected on dir {os.path.relpath(full_d, root)}: {oct(st_sub.st_mode)}")
    for fname in filenames:
        full = os.path.join(dirpath, fname)
        rel = os.path.relpath(full, root).replace("\\", "/")
        st = os.lstat(full)
        require(not stat.S_ISLNK(st.st_mode), f"Symlink file rejected: {rel}")
        require(stat.S_ISREG(st.st_mode), f"Non-regular file (FIFO/device/socket) rejected: {rel}")
        require((st.st_mode & 0o002) == 0, f"World-writable file permission on {rel}: {oct(st.st_mode)}")
        require((st.st_mode & 0o7000) == 0, f"Special mode bits rejected on {rel}: {oct(st.st_mode)}")
        require(st.st_size < 10_000_000, f"File exceeds 10MB limit: {rel} ({st.st_size})")
        if rel == "MANIFEST.sha256":
            continue
        actual_files.add(rel)

missing = sorted(set(expected_files.keys()) - actual_files)
extra = sorted(actual_files - set(expected_files.keys()))
require(not missing, f"Missing files from MANIFEST inventory: {missing}")
require(not extra, f"Unexpected unlisted files in inventory: {extra}")

flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
for rel in sorted(expected_files.keys()):
    full = os.path.join(root, rel)
    fd = os.open(full, flags)
    try:
        st_f = os.fstat(fd)
        require(stat.S_ISREG(st_f.st_mode), f"FD not regular file: {rel}")
        h = hashlib.sha256()
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            h.update(chunk)
        actual = h.hexdigest()
    finally:
        os.close(fd)
    require(actual == expected_files[rel], f"SHA-256 mismatch on {rel}: expected {expected_files[rel]}, got {actual}")

print(f"MANIFEST_{stage}_OK: {len(expected_files)} files verified; manifest_sha256={manifest_sha}")
PYEOF
}

if [ "${1:-}" = "--check-manifest-only" ]; then
  verify_manifest "ONLY"
  exit 0
fi

TMP_BASE="$(cd "${TMPDIR:-/tmp}" && pwd -P)"
TMP_WORK="$(mktemp -d "$TMP_BASE/non2lc_3sphere_verify_all.XXXXXX")"
TMP_WORK="$(cd "$TMP_WORK" && pwd -P)"
trap 'rm -rf "$TMP_WORK"' EXIT

echo "========================================================================"
echo "[0/5] Pre-run MANIFEST.sha256 integrity, permission, & inventory gate"
echo "========================================================================"
verify_manifest "PRE" | tee "$TMP_WORK/manifest_pre.log"
INIT_SHA="$(sed -nE 's/^MANIFEST_PRE_OK:.*manifest_sha256=([0-9a-f]{64})$/\1/p' "$TMP_WORK/manifest_pre.log")"

echo "========================================================================"
echo "[1/5] Layer 1 — Pure Zero-Mathlib Lean 4.36.0 (3 kernels across 4 runs)"
echo "========================================================================"
LEAN_EXPORT_JSON="$TMP_WORK/lean_evaluated_export.json"
LEAN_BUILD_DIR="$TMP_WORK/lean_build_cache"
PYTHON_BIN="$PY" bash "$ROOT/lean/verify_lean.sh" \
  --export-lean-json "$LEAN_EXPORT_JSON" \
  --keep-build-dir "$LEAN_BUILD_DIR"

echo "========================================================================"
echo "[2/5] Layer 2 — Dual independent zero-float verifiers + Lean-eval sync"
echo "========================================================================"
CXX="$(resolve_cxx)"
CPP_O3="$TMP_WORK/verify_non2lc_o3"
CPP_ASAN="$TMP_WORK/verify_non2lc_asan"
"$CXX" -std=c++17 -O3 -Wall -Wextra -Werror "$ROOT/verifiers/verify_non2lc_cpp.cpp" -o "$CPP_O3"
"$CXX" -std=c++17 -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_non2lc_cpp.cpp" -o "$CPP_ASAN"

"$CPP_O3" --root "$ROOT" --out "$TMP_WORK/cpp_o3.json"
"$CPP_ASAN" --root "$ROOT" --out "$TMP_WORK/cpp_asan.json"
cmp -s "$TMP_WORK/cpp_o3.json" "$TMP_WORK/cpp_asan.json" || { echo "ERROR: C++17 -O3 != ASan/UBSan output!" >&2; exit 1; }
cmp -s "$TMP_WORK/cpp_o3.json" "$ROOT/receipts/verifiers/cpp17_summary.json" || { echo "ERROR: C++17 output != committed receipt!" >&2; exit 1; }
echo "CPP17_VERIFIER_O3_ASAN_RECEIPT_EXACT_MATCH: PASS"

"$PY" -O -B "$ROOT/verifiers/verify_non2lc_python.py" \
  --root "$ROOT" \
  --lean-export "$LEAN_EXPORT_JSON" \
  --out "$TMP_WORK/py_out.json"
cmp -s "$TMP_WORK/py_out.json" "$ROOT/receipts/verifiers/python_summary.json" || { echo "ERROR: Python verifier output != committed receipt!" >&2; exit 1; }
echo "PYTHON_VERIFIER_AND_LEAN_EVAL_SYNC_EXACT_MATCH: PASS"

echo "========================================================================"
echo "[3/5] Layer 3 — Adversarial tamper, manifest security, & hygiene suite"
echo "========================================================================"
echo "--- Running tamper suite under python3 -O -B ---"
"$PY" -O -B "$ROOT/audit/tamper_suite.py" \
  --root "$ROOT" \
  --cpp-o3 "$CPP_O3" \
  --cpp-asan "$CPP_ASAN" \
  --lean-export "$LEAN_EXPORT_JSON" \
  --lean-build-dir "$LEAN_BUILD_DIR" \
  --python-bin "$PY"
echo "--- Running tamper suite under python3 -B ---"
"$PY" -B "$ROOT/audit/tamper_suite.py" \
  --root "$ROOT" \
  --cpp-o3 "$CPP_O3" \
  --cpp-asan "$CPP_ASAN" \
  --lean-export "$LEAN_EXPORT_JSON" \
  --lean-build-dir "$LEAN_BUILD_DIR" \
  --python-bin "$PY"

echo "========================================================================"
echo "[4/5] Layer 4 — 2/2 bit-exact deterministic Tectonic PDF reproducibility"
echo "========================================================================"
TECTONIC="$(resolve_bin "${TECTONIC_BIN:-}" tectonic)"
mkdir -p "$TMP_WORK/pdf1" "$TMP_WORK/pdf2"
cp "$ROOT/paper/non_2lc_3sphere_cert.tex" "$TMP_WORK/pdf1/"
cp "$ROOT/paper/non_2lc_3sphere_cert.tex" "$TMP_WORK/pdf2/"
(cd "$TMP_WORK/pdf1" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --keep-logs non_2lc_3sphere_cert.tex) > "$TMP_WORK/tec1.log" 2>&1
(cd "$TMP_WORK/pdf2" && TZ=UTC SOURCE_DATE_EPOCH=1798329600 "$TECTONIC" -X compile --keep-logs non_2lc_3sphere_cert.tex) > "$TMP_WORK/tec2.log" 2>&1
for eng_log in "$TMP_WORK/pdf1/non_2lc_3sphere_cert.log" "$TMP_WORK/pdf2/non_2lc_3sphere_cert.log"; do
  if [ ! -f "$eng_log" ]; then
    echo "ERROR: Missing Tectonic engine log: $eng_log" >&2
    exit 1
  fi
done
for logf in "$TMP_WORK/tec1.log" "$TMP_WORK/tec2.log"; do
  if grep -E "(Warning|warning|Overfull|Underfull|Token not allowed in a PDF string)" "$logf" >/dev/null 2>&1; then
    echo "ERROR: Tectonic console emitted warnings or bad boxes in $logf:" >&2
    grep -nE "(Warning|warning|Overfull|Underfull|Token not allowed in a PDF string)" "$logf" >&2
    exit 1
  fi
done
for eng_log in "$TMP_WORK/pdf1/non_2lc_3sphere_cert.log" "$TMP_WORK/pdf2/non_2lc_3sphere_cert.log"; do
  if grep -E "(LaTeX Warning|Package [^ ]+ Warning|Class [^ ]+ Warning|pdfTeX warning|xdvipdfmx:warning|Overfull|Underfull|Token not allowed in a PDF string|Missing character|Undefined control sequence)" "$eng_log" >/dev/null 2>&1; then
    echo "ERROR: TeX engine log emitted warnings or bad boxes in $eng_log:" >&2
    grep -nE "(LaTeX Warning|Package [^ ]+ Warning|Class [^ ]+ Warning|pdfTeX warning|xdvipdfmx:warning|Overfull|Underfull|Token not allowed in a PDF string|Missing character|Undefined control sequence)" "$eng_log" >&2
    exit 1
  fi
done
cmp -s "$TMP_WORK/pdf1/non_2lc_3sphere_cert.pdf" "$TMP_WORK/pdf2/non_2lc_3sphere_cert.pdf" || {
  echo "ERROR: Tectonic PDF build is NOT deterministic across 2 runs!" >&2
  exit 1
}
cmp -s "$TMP_WORK/pdf1/non_2lc_3sphere_cert.pdf" "$ROOT/paper/non_2lc_3sphere_cert.pdf" || {
  echo "ERROR: Rebuilt PDF does not match committed paper/non_2lc_3sphere_cert.pdf!" >&2
  exit 1
}
echo "TECTONIC_PDF_2OF2_BITEXACT_0WARNINGS: PASS"

echo "========================================================================"
echo "[5/5] Post-run MANIFEST.sha256 continuity check (INIT == FINAL)"
echo "========================================================================"
verify_manifest "POST" | tee "$TMP_WORK/manifest_post.log"
FINAL_SHA="$(sed -nE 's/^MANIFEST_POST_OK:.*manifest_sha256=([0-9a-f]{64})$/\1/p' "$TMP_WORK/manifest_post.log")"
if [ "$INIT_SHA" != "$FINAL_SHA" ]; then
  echo "ERROR: Manifest digest mutated during verification ($INIT_SHA != $FINAL_SHA)!" >&2
  exit 1
fi
echo "========================================================================"
echo "ALL 4 VERIFICATION LAYERS PASSED CLEANLY (manifest_sha256=$FINAL_SHA)"
echo "========================================================================"
