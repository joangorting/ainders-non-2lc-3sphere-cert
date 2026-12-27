#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Adversarial tamper, manifest security, and deep text/PDF hygiene suite.

Runs cleanly under BOTH `python3` and `python3 -O -B` (Python 3.10+, zero bare `assert`, zero floats).
Exercises exactly 125 diagnostic-matched positive & negative controls (14 positive, 111 negative) across:
  - Dual-verifier (C++17 -O3, C++17 ASan/UBSan, Python stdlib) positive & negative controls:
      * Tetrahedron corruption (duplicate tet, unsorted vertices, out-of-bounds vertex, f_vector mismatch,
        2^32 integer-narrowing inputs, bad orientation bit, bad dual-edge endpoint)
      * Pachner tamper (illegal 1-4 move, bad 4-1 star, truncated move list on S27/S57/C4*C6)
      * Knot L tamper (wrong knot_L)
      * Edge sign s_bits tamper (S27 & S57), T_ref bad depth, T_ref root sentinel tamper, short/long
        tref_parent and marked rows (verified crash-free under C++17 ASan/UBSan and Python), marked bad
        vertex, q_corner flip, y_corner corruption, duplicate pivot, linearly dependent basis
      * Solid torus tamper (missing tet, filled core, bad core/boundary_verts metadata)
      * C_4 * C_6 tamper (corrupted dual_edges triangle vs tetrahedra, bad orient_bits, header count
        mismatch, broken/swapped spanning trees, illegal completion order)
      * Strict zero-float, zero-bool, zero-duplicate-key JSON rejection (C++17 ASan & Python stdlib)
      * Python --skip-lean-sync false-attestation guard
  - Real Lean-evaluated constant synchronization negative controls (including witness name desync and a
    live Lean 4.36.0 comment-bypass attack placing valid data inside a block comment while altering the
    actual Lean definition)
  - Safe build-directory guard (`lean/verify_lean.sh --keep-build-dir` refuses existing directory intact)
  - Strict axiom allowlist, NDJSON export validator, and kernel-count decomposition negative controls
  - Manifest integrity & security controls (clean clone with .git/, umask 002 group-write, world-writable
    file rejection, special mode bit rejection on directories, symlink injection, extra file, bad
    EXPECTED_MANIFEST_SHA256, mutated file content)
  - Full manifest-derived non-PDF text hygiene scan (ZERO self-exemption, scanning this script itself,
    enforcing generic public hygiene: absolute local paths, draft/review markers, invisible/bidi Unicode)
  - Deep decompressed PDF Flate-stream & kerning-joined TJ/Tj text hygiene scan + kerned negative controls.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import zlib


EXPECTED_TOTAL_CONTROLS = 125
EXPECTED_POS_CONTROLS = 14
EXPECTED_NEG_CONTROLS = 111

# Generic public hygiene regexes constructed dynamically so this file scans itself cleanly.
STRUCTURAL_FORBIDDEN_PATTERNS = [
    (chr(47) + "Users" + chr(47), 0),
    (chr(47) + "home" + chr(47), 0),
    (chr(47) + "tmp" + chr(47), 0),
    (chr(92) + chr(92) + "Users" + chr(92) + chr(92), 0),
    (r"\b" + "TO" + "DO" + r"\b", 0),
    (r"\b" + "FIX" + "ME" + r"\b", 0),
    (r"\b(?:" + "BLO" + "CKER|" + "MAJ" + "OR|" + "MIN" + r"OR)-\d+\b", 0),
]

FORBIDDEN_UNICODE_CODEPOINTS = frozenset({
    0x061C,  # Arabic letter mark (bidi)
    0x200B, 0x200C, 0x200D,  # Zero-width space/joiners
    0x200E, 0x200F,  # LRM / RLM
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E,  # Bidi embedding/override
    0x2060,  # Word joiner
    0x2066, 0x2067, 0x2068, 0x2069,  # Bidi isolates
    0xFEFF,  # BOM / ZWNBSP
})


def check_unicode_control_hygiene(text, source_label):
    for idx, ch in enumerate(text):
        cp = ord(ch)
        if cp in FORBIDDEN_UNICODE_CODEPOINTS:
            raise RuntimeError(
                f"Hygiene violation in {source_label}: forbidden invisible/bidi Unicode U+{cp:04X} at offset {idx}"
            )
        if (cp < 0x20 and ch not in "\t\n\r") or (0x7F <= cp <= 0x9F):
            raise RuntimeError(
                f"Hygiene violation in {source_label}: forbidden control char U+{cp:04X} at offset {idx}"
            )


def check_text_hygiene(text, source_label, check_controls=True):
    for pat, flags in STRUCTURAL_FORBIDDEN_PATTERNS:
        m = re.search(pat, text, flags)
        if m is not None:
            raise RuntimeError(
                f"Hygiene violation in {source_label}: matched structural pattern -> {m.group(0)!r}"
            )
    if check_controls:
        check_unicode_control_hygiene(text, source_label)


class Counter:
    def __init__(self):
        self.passed = 0
        self.pos = 0
        self.neg = 0

    def ok_pos(self, name):
        self.passed += 1
        self.pos += 1
        print(f"  [PASS +] {name}")

    def ok_neg(self, name):
        self.passed += 1
        self.neg += 1
        print(f"  [PASS -] {name}")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def run_cmd(cmd, cwd=None, env=None):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)


def expect_fail(cmd, needle_regex, label, counter, cwd=None, env=None):
    res = run_cmd(cmd, cwd=cwd, env=env)
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    require(res.returncode != 0, f"[{label}] Expected failure, got exit 0! Output: {combined[:300]}")
    if needle_regex:
        require(re.search(needle_regex, combined, re.I) is not None,
                f"[{label}] Failed as expected, but diagnostic did not match /{needle_regex}/: {combined[:400]}")
    counter.ok_neg(label)


def expect_pass(cmd, label, counter, cwd=None, env=None):
    res = run_cmd(cmd, cwd=cwd, env=env)
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    require(res.returncode == 0, f"[{label}] Expected exit 0, got {res.returncode}: {combined[:400]}")
    counter.ok_pos(label)
    return res


def copy_data_sandbox(root, tmp_dir):
    sb = os.path.join(tmp_dir, "sb_" + hashlib.sha256(os.urandom(8)).hexdigest()[:12])
    os.makedirs(os.path.join(sb, "data"), exist_ok=True)
    for fn in os.listdir(os.path.join(root, "data")):
        if fn.endswith(".json"):
            shutil.copy2(os.path.join(root, "data", fn), os.path.join(sb, "data", fn))
    return sb


def mutate_json(sb, fname, mutator):
    p = os.path.join(sb, "data", fname)
    with open(p, encoding="utf-8") as f:
        d = json.load(f)
    mutator(d)
    with open(p, "w", encoding="utf-8") as f:
        json.dump(d, f)
        f.write("\n")


T1_LIGATURES = {
    0x1B: "ff",
    0x1C: "fi",
    0x1D: "fl",
    0x1E: "ffi",
    0x1F: "ffl",
}


def decode_pdf_literal(raw_bytes):
    """Decode PDF literal string escapes (\\(, \\), \\\\, octal \\ddd, T1 ligatures)."""
    out = []
    i = 0
    n = len(raw_bytes)
    while i < n:
        b = raw_bytes[i]
        if b == 0x5C and i + 1 < n:
            nxt = raw_bytes[i + 1]
            if nxt in (0x0A, 0x0D):
                i += 2
                if nxt == 0x0D and i < n and raw_bytes[i] == 0x0A:
                    i += 1
                continue
            elif 0x30 <= nxt <= 0x37:
                oct_digits = [nxt]
                j = i + 2
                while j < n and len(oct_digits) < 3 and 0x30 <= raw_bytes[j] <= 0x37:
                    oct_digits.append(raw_bytes[j])
                    j += 1
                val = int(bytes(oct_digits).decode("ascii"), 8) & 0xFF
                out.append(T1_LIGATURES.get(val, chr(val)))
                i = j
                continue
            else:
                esc_map = {ord("n"): "\n", ord("r"): "\r", ord("t"): "\t", ord("b"): "\b", ord("f"): "\f"}
                out.append(esc_map.get(nxt, chr(nxt)))
                i += 2
                continue
        out.append(T1_LIGATURES.get(b, chr(b)))
        i += 1
    return "".join(out)


def float_free_neg_space(num_str):
    """Return True iff decimal string num_str represents a value <= -150 (zero floating-point)."""
    s = num_str.strip()
    if not s or s[0] != "-":
        return False
    body = s[1:]
    if "." in body:
        body = body.split(".", 1)[0]
    if not body or not body.isdigit():
        return False
    return int(body) >= 150


def extract_pdf_text_runs(stream_bytes):
    """Parse PDF content stream Tj and TJ operators, joining kerned glyph strings."""
    results = []
    i = 0
    n = len(stream_bytes)
    bt_words = []
    bt_compact = []

    def read_literal(pos):
        depth = 0
        start = pos + 1
        j = pos
        while j < n:
            ch = stream_bytes[j]
            if ch == 0x5C:
                j += 2
                continue
            if ch == 0x28:
                depth += 1
            elif ch == 0x29:
                depth -= 1
                if depth == 0:
                    return decode_pdf_literal(stream_bytes[start:j]), j + 1
            j += 1
        return decode_pdf_literal(stream_bytes[start:]), n

    def read_hex(pos):
        end = stream_bytes.find(b">", pos + 1)
        if end == -1:
            return "", n
        hx = re.sub(rb"\s+", b"", stream_bytes[pos + 1:end])
        if len(hx) % 2 == 1:
            hx += b"0"
        try:
            raw_h = bytes.fromhex(hx.decode("ascii"))
            return raw_h.decode("latin-1", errors="ignore"), end + 1
        except ValueError:
            return "", end + 1

    while i < n:
        ch = stream_bytes[i]
        if ch == 0x5B:
            j = i + 1
            parts_spaced = []
            parts_compact = []
            while j < n:
                c2 = stream_bytes[j]
                if c2 == 0x5D:
                    j += 1
                    break
                elif c2 == 0x28:
                    s, j = read_literal(j)
                    parts_spaced.append(s)
                    parts_compact.append(s)
                elif c2 == 0x3C and j + 1 < n and stream_bytes[j + 1] != 0x3C:
                    s, j = read_hex(j)
                    parts_spaced.append(s)
                    parts_compact.append(s)
                elif c2 in b"+-0123456789.":
                    k = j + 1
                    while k < n and stream_bytes[k] in b"+-0123456789.":
                        k += 1
                    num_s = stream_bytes[j:k].decode("ascii", errors="ignore")
                    if float_free_neg_space(num_s):
                        parts_spaced.append(" ")
                    j = k
                else:
                    j += 1
            k = j
            while k < n and stream_bytes[k] in b" \t\r\n":
                k += 1
            if stream_bytes[k:k + 2] == b"TJ":
                s_sp = "".join(parts_spaced)
                s_cp = "".join(parts_compact)
                if s_sp:
                    results.append(s_sp)
                    bt_words.append(s_sp)
                if s_cp:
                    results.append(s_cp)
                    bt_compact.append(s_cp)
                i = k + 2
                continue
            i = j
            continue
        elif ch == 0x28:
            s, j = read_literal(i)
            k = j
            while k < n and stream_bytes[k] in b" \t\r\n":
                k += 1
            if stream_bytes[k:k + 2] == b"Tj" or stream_bytes[k:k + 1] in (b"'", b'"'):
                if s:
                    results.append(s)
                    bt_words.append(s)
                    bt_compact.append(s)
                i = k + (2 if stream_bytes[k:k + 2] == b"Tj" else 1)
                continue
            i = j
            continue
        elif stream_bytes[i:i + 2] == b"ET" and (i == 0 or stream_bytes[i - 1] in b" \t\r\n]>)"):
            if bt_words:
                results.append(" ".join(bt_words))
                results.append("".join(bt_compact))
                bt_words = []
                bt_compact = []
            i += 2
            continue
        i += 1
    if bt_words:
        results.append(" ".join(bt_words))
        results.append("".join(bt_compact))
    return results


def scan_pdf_hygiene(pdf_path):
    raw = open(pdf_path, "rb").read()
    require(raw.startswith(b"%PDF-"), "Invalid PDF header")
    texts = [raw.decode("latin-1", errors="ignore")]
    pos = 0
    stream_count = 0
    while True:
        m = re.search(rb"stream\r?\n", raw[pos:])
        if not m:
            break
        s_start = pos + m.end()
        e_idx = raw.find(b"endstream", s_start)
        if e_idx == -1:
            break
        chunk = raw[s_start:e_idx].strip(b"\r\n")
        pos = e_idx + 9
        try:
            decomp = zlib.decompress(chunk)
            stream_count += 1
            texts.append(decomp.decode("latin-1", errors="ignore"))
            texts.extend(extract_pdf_text_runs(decomp))
        except zlib.error:
            pass
    require(stream_count > 0, "Expected at least one decompressed Flate stream in PDF")
    joined = "\n".join(texts)
    check_text_hygiene(joined, f"PDF({os.path.basename(pdf_path)})", check_controls=False)
    for run in texts[1:]:
        for cp_ch in run:
            cp = ord(cp_ch)
            if cp in FORBIDDEN_UNICODE_CODEPOINTS:
                raise RuntimeError(
                    f"Hygiene violation in PDF({os.path.basename(pdf_path)}): invisible/bidi U+{cp:04X}"
                )
    return stream_count


def make_synthetic_pdf_with_stream(stream_bytes):
    comp = zlib.compress(stream_bytes)
    parts = [
        b"%PDF-1.4\n",
        b"1 0 obj\n<< /Length " + str(len(comp)).encode("ascii") + b" /Filter /FlateDecode >>\nstream\n",
        comp,
        b"\nendstream\nendobj\n%%EOF\n",
    ]
    return b"".join(parts)


def resolve_lean_toolchain():
    env_tc = os.environ.get("LEAN_TOOLCHAIN_BIN")
    if env_tc and os.path.isfile(os.path.join(env_tc, "lean")):
        return env_tc
    tc = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin")
    if os.path.isfile(os.path.join(tc, "lean")):
        return tc
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    parser.add_argument("--cpp-o3", default=None)
    parser.add_argument("--cpp-asan", default=None)
    parser.add_argument("--lean-export", default=None)
    parser.add_argument("--lean-build-dir", default=None)
    parser.add_argument("--python-bin", default=sys.executable)
    args = parser.parse_args()

    root = os.path.abspath(args.root)
    py = args.python_bin
    py_ver = os.path.join(root, "verifiers", "verify_non2lc_python.py")
    ax_chk = os.path.join(root, "verifiers", "check_axioms_output.py")
    nd_chk = os.path.join(root, "verifiers", "check_ndjson_export.py")
    lean_sh = os.path.join(root, "lean", "verify_lean.sh")
    c = Counter()

    with tempfile.TemporaryDirectory(prefix="non2lc_tamper_") as tmp:
        cpp_o3 = args.cpp_o3
        cpp_asan = args.cpp_asan
        if cpp_o3 is None or cpp_asan is None:
            cxx = shutil.which("clang++") or shutil.which("g++")
            require(cxx is not None, "Could not locate clang++ or g++")
            cpp_src = os.path.join(root, "verifiers", "verify_non2lc_cpp.cpp")
            if cpp_o3 is None:
                cpp_o3 = os.path.join(tmp, "verify_non2lc_o3")
                res = run_cmd([cxx, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", cpp_src, "-o", cpp_o3])
                require(res.returncode == 0, f"Failed to compile C++17 -O3: {res.stderr}")
            if cpp_asan is None:
                cpp_asan = os.path.join(tmp, "verify_non2lc_asan")
                res = run_cmd([cxx, "-std=c++17", "-O1", "-fsanitize=address,undefined",
                               "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", cpp_src, "-o", cpp_asan])
                require(res.returncode == 0, f"Failed to compile C++17 ASan: {res.stderr}")

        lean_export = args.lean_export
        lean_build_dir = args.lean_build_dir
        if lean_export is None or lean_build_dir is None:
            gen_export = os.path.join(tmp, "lean_export.json")
            cmd_export = ["bash", lean_sh, "--export-only", gen_export]
            if lean_build_dir is None:
                lean_build_dir = os.path.join(tmp, "lean_build_cache")
                cmd_export.extend(["--keep-build-dir", lean_build_dir])
            res = run_cmd(cmd_export)
            require(res.returncode == 0, f"Failed to generate Lean export: {(res.stdout + res.stderr)[-800:]}")
            if lean_export is None:
                lean_export = gen_export

        print("=== [A] Baseline Positive Controls ===")
        expect_pass([cpp_o3, "--root", root], "C++17 -O3 clean baseline", c)
        expect_pass([cpp_asan, "--root", root], "C++17 ASan/UBSan clean baseline", c)
        expect_pass([py, "-O", "-B", py_ver, "--root", root, "--lean-export", lean_export],
                    "Python -O clean baseline + Lean-eval sync", c)
        expect_pass([py, "-B", py_ver, "--root", root, "--lean-export", lean_export],
                    "Python normal baseline + Lean-eval sync", c)

        cpp_rec = json.load(open(os.path.join(root, "receipts", "verifiers", "cpp17_summary.json"), encoding="utf-8"))
        py_rec = json.load(open(os.path.join(root, "receipts", "verifiers", "python_summary.json"), encoding="utf-8"))
        for key in ("witness_s27_258", "witness_s57_576", "solid_torus_12v_27t", "c4_join_c6"):
            require(cpp_rec[key] == py_rec[key], f"Receipt parity mismatch on {key}")
        c.ok_pos("C++17 vs Python receipt exact field parity (all 4 datasets)")

        cff_txt = open(os.path.join(root, "CITATION.cff"), encoding="utf-8").read()
        require("cff-version: 1.2.0" in cff_txt and "0009-0001-5943-3957" in cff_txt and "Anders" in cff_txt,
                "CITATION.cff missing required fields")
        c.ok_pos("CITATION.cff 1.2.0 metadata & ORCID present")

        lean_dir = os.path.join(root, "lean", "Non2LC3SphereCert")
        for fn in sorted(os.listdir(lean_dir)):
            if not fn.endswith(".lean"):
                continue
            src = open(os.path.join(lean_dir, fn), encoding="utf-8").read()
            for bad_pat in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bFloat\b", r"^\s*axiom\b"):
                require(re.search(bad_pat, src, re.M) is None, f"Forbidden Lean token /{bad_pat}/ in {fn}")
        c.ok_pos("Lean source audit: zero sorry/admit/native_decide/Float/axiom across all 10 modules")

        print("=== [B] Dual-Verifier Negative Controls (C++17 -O3, C++17 ASan, Python) ===")
        dual_tampers = [
            ("s27_duplicate_tet", "witness_s27_258.json",
             lambda d: d["tets"].__setitem__(1, list(d["tets"][0])), r"sorted|duplicate"),
            ("s27_unsorted_tet_verts", "witness_s27_258.json",
             lambda d: d["tets"].__setitem__(0, list(reversed(d["tets"][0]))), r"tet|sorted|invalid"),
            ("s27_oob_vertex", "witness_s27_258.json",
             lambda d: d["tets"][0].__setitem__(3, 99), r"tet|invalid|bad"),
            ("s27_bad_orient_bit", "witness_s27_258.json",
             lambda d: d["orient_bits"].__setitem__(5, 1 - d["orient_bits"][5]), r"orient"),
            ("s27_bad_dual_edge_endpoint", "witness_s27_258.json",
             lambda d: d["dual_edges"][0].__setitem__(0, d["dual_edges"][0][0] + 1), r"dual_edges|endpoint"),
            ("s27_pachner_illegal_14", "witness_s27_258.json",
             lambda d: d["pachner_moves"].insert(0, {"move": "1-4", "tet": d["tets"][0], "new_vert": 27}), r"1-4|disallowed"),
            ("s27_pachner_truncated", "witness_s27_258.json",
             lambda d: d["pachner_moves"].pop(), r"final|size|5"),
            ("s27_pachner_bad_star", "witness_s27_258.json",
             lambda d: d["pachner_moves"].__setitem__(0, {"move": "4-1", "vertex": 0, "new_tet": [1, 2, 3, 4]}), r"4-1|star|simplicial"),
            ("s27_knot_wrong_L", "witness_s27_258.json",
             lambda d: d.__setitem__("knot_L", [0, 1, 3]), r"knot_L|0,1,2"),
            ("s27_sign_flip", "witness_s27_258.json",
             lambda d: d["s_bits"].__setitem__(0, 1 - d["s_bits"][0]), r"holonomy|sign"),
            ("s27_tref_bad_depth", "witness_s27_258.json",
             lambda d: d["tref_depth"].__setitem__(1, 0), r"t_ref|tref"),
            ("s27_marked_bad_vertex", "witness_s27_258.json",
             lambda d: d["marked"][0].__setitem__(0, 26), r"marked"),
            ("s27_q_corner_flip", "witness_s27_258.json",
             lambda d: d["q_corner"].__setitem__(0, 1 - d["q_corner"][0]), r"q_corner"),
            ("s27_y_corner_corrupt", "witness_s27_258.json",
             lambda d: d["basis_y_corners"][0].__setitem__(0, (d["basis_y_corners"][0][0] + 1) % 3), r"corner|potential|t_ref|pivot|s_3"),
            ("s27_pivot_duplicate", "witness_s27_258.json",
             lambda d: d["piv_edges"].__setitem__(1, d["piv_edges"][0]), r"pivot"),
            ("s27_linear_dep_basis", "witness_s27_258.json",
             lambda d: d["basis_y_corners"].__setitem__(1, list(d["basis_y_corners"][0])), r"pivot|identity"),
            ("s57_sign_flip", "witness_s57_576.json",
             lambda d: d["s_bits"].__setitem__(10, 1 - d["s_bits"][10]), r"holonomy|sign"),
            ("s57_pachner_truncated", "witness_s57_576.json",
             lambda d: d["pachner_moves"].pop(), r"final|size|5"),
            ("s57_y_corner_corrupt", "witness_s57_576.json",
             lambda d: d["basis_y_corners"][0].__setitem__(7, (d["basis_y_corners"][0][7] + 1) % 3), r"corner|potential|t_ref|pivot|s_3"),
            ("solid_torus_missing_tet", "solid_torus_12v_27t.json",
             lambda d: d["tets"].pop(), r"solid torus|27"),
            ("solid_torus_core_filled", "solid_torus_12v_27t.json",
             lambda d: d["tets"].__setitem__(0, [0, 1, 2, 3]), r"core|filled|multiplicity|f-vector|link"),
            ("c4c6_corrupt_dual_edge_triangle", "c4_join_c6.json",
             lambda d: d["dual_edges"][0].__setitem__(4, 9), r"dual_edges|mismatch|derived"),
            ("c4c6_bad_orient_bit", "c4_join_c6.json",
             lambda d: d["orient_bits"].__setitem__(3, 1 - d["orient_bits"][3]), r"orient"),
            ("c4c6_pachner_truncated", "c4_join_c6.json",
             lambda d: d["pachner_moves"].pop(), r"final|size|5"),
            ("c4c6_bad_tree_disconnected", "c4_join_c6.json",
             lambda d: d["bad_tree_edges"].__setitem__(0, d["bad_tree_edges"][1]), r"distinct|duplicate|23"),
            ("c4c6_bad_tree_replaced_by_good", "c4_join_c6.json",
             lambda d: d.__setitem__("bad_tree_edges", list(d["good_tree_edges"])), r"bad tree closure|23"),
            ("c4c6_good_tree_replaced_by_bad", "c4_join_c6.json",
             lambda d: d.__setitem__("good_tree_edges", list(d["bad_tree_edges"])), r"good tree closure|48"),
            ("s27_bad_f_vector", "witness_s27_258.json",
             lambda d: d["f_vector"].__setitem__(1, d["f_vector"][1] + 1), r"f_vector"),
            ("s27_int32_narrowing_vertex", "witness_s27_258.json",
             lambda d: d["tets"][0].__setitem__(0, d["tets"][0][0] + (1 << 32)), r"32-bit|range|tet|invalid"),
            ("s27_int32_narrowing_sbit", "witness_s27_258.json",
             lambda d: d["s_bits"].__setitem__(0, d["s_bits"][0] + (1 << 32)), r"32-bit|range|s_bit"),
            ("solid_torus_bad_core", "solid_torus_12v_27t.json",
             lambda d: d.__setitem__("core", [0, 1, 3]), r"core"),
            ("solid_torus_bad_boundary_verts", "solid_torus_12v_27t.json",
             lambda d: d["boundary_verts"].__setitem__(0, 2), r"boundary_verts"),
            ("c4c6_bad_num_verts", "c4_join_c6.json",
             lambda d: d.__setitem__("num_verts", 11), r"header|counts"),
            ("c4c6_bad_num_edges", "c4_join_c6.json",
             lambda d: d.__setitem__("num_edges", 47), r"header|counts"),
            ("c4c6_illegal_completion_order", "c4_join_c6.json",
             lambda d: d.__setitem__("good_completion_order",
                                     [d["good_completion_order"][3]] + d["good_completion_order"][1:3] +
                                     [d["good_completion_order"][0]] + d["good_completion_order"][4:]),
             r"illegal|completion|good_completion_order"),
            ("s27_bad_tref_root_sentinel", "witness_s27_258.json",
             lambda d: d["tref_parent"].__setitem__(0, [77, -5]), r"root|sentinel|t_ref|tref"),
        ]
        for idx, (label, fname, fn, pat) in enumerate(dual_tampers):
            sb = copy_data_sandbox(root, tmp)
            mutate_json(sb, fname, fn)
            expect_fail([py, "-O", "-B", py_ver, "--root", sb, "--skip-lean-sync"], pat, f"Python rejects {label}", c)
            cpp_bin = cpp_asan if (idx % 3 == 0) else cpp_o3
            tag = "C++17 ASan" if (idx % 3 == 0) else "C++17 -O3"
            expect_fail([cpp_bin, "--root", sb], pat, f"{tag} rejects {label}", c)

        # Malformed short/long inner-row controls (explicitly run under C++17 ASan/UBSan + Python)
        for label, fn, pat in [
            ("s27_short_tref_parent_row", lambda d: d["tref_parent"].__setitem__(1, []), r"t_ref|parent|length"),
            ("s27_long_tref_parent_row", lambda d: d["tref_parent"].__setitem__(1, [0, 0, 0]), r"t_ref|parent|length"),
            ("s27_short_marked_row", lambda d: d["marked"].__setitem__(0, [0, 0]), r"marked|length"),
            ("s27_long_marked_row", lambda d: d["marked"].__setitem__(0, [0, 0, 0, 0]), r"marked|length"),
        ]:
            sb = copy_data_sandbox(root, tmp)
            mutate_json(sb, "witness_s27_258.json", fn)
            expect_fail([py, "-O", "-B", py_ver, "--root", sb, "--skip-lean-sync"], pat, f"Python rejects {label}", c)
            expect_fail([cpp_asan, "--root", sb], pat, f"C++17 ASan rejects {label}", c)

        sb_flt = copy_data_sandbox(root, tmp)
        p_st = os.path.join(sb_flt, "data", "solid_torus_12v_27t.json")
        raw_st = open(p_st, encoding="utf-8").read()
        mut_flt = raw_st.replace(": 12", ": 12.0", 1)
        require(mut_flt != raw_st, "Failed to inject float literal into solid_torus_12v_27t.json")
        open(p_st, "w", encoding="utf-8").write(mut_flt)
        expect_fail([cpp_asan, "--root", sb_flt], r"float", "C++17 ASan rejects floating-point JSON literal", c)
        expect_fail([py, "-O", "-B", py_ver, "--root", sb_flt, "--skip-lean-sync"], r"float",
                    "Python rejects floating-point JSON literal", c)

        sb_bool = copy_data_sandbox(root, tmp)
        p_st_b = os.path.join(sb_bool, "data", "solid_torus_12v_27t.json")
        raw_st_b = open(p_st_b, encoding="utf-8").read()
        mut_bool = raw_st_b.replace("    1,\n", "    true,\n", 1)
        require(mut_bool != raw_st_b, "Failed to inject boolean literal into solid_torus_12v_27t.json")
        open(p_st_b, "w", encoding="utf-8").write(mut_bool)
        expect_fail([py, "-O", "-B", py_ver, "--root", sb_bool, "--skip-lean-sync"], r"boolean",
                    "Python rejects boolean-as-integer JSON literal", c)

        sb_dup = copy_data_sandbox(root, tmp)
        p_st_d = os.path.join(sb_dup, "data", "solid_torus_12v_27t.json")
        raw_st_d = open(p_st_d, encoding="utf-8").read()
        mut_dup = raw_st_d.replace('"num_verts": 12,', '"num_verts": 12, "num_verts": 12,', 1)
        require(mut_dup != raw_st_d, "Failed to inject duplicate key into solid_torus_12v_27t.json")
        open(p_st_d, "w", encoding="utf-8").write(mut_dup)
        expect_fail([py, "-O", "-B", py_ver, "--root", sb_dup, "--skip-lean-sync"], r"duplicate",
                    "Python rejects duplicate JSON key", c)

        # Negative control: --skip-lean-sync must NOT emit lean_data_sync_verified=true or match receipt
        res_skip = run_cmd([py, "-O", "-B", py_ver, "--root", root, "--skip-lean-sync"])
        require(res_skip.returncode == 0, f"--skip-lean-sync unexpectedly failed: {res_skip.stderr[:300]}")
        skip_json = json.loads(res_skip.stdout)
        sync_val = skip_json.get("lean_data_sync_verified")
        require(sync_val is False,
                f"--skip-lean-sync emitted lean_data_sync_verified={sync_val!r} (expected False)")
        committed_py_raw = open(os.path.join(root, "receipts", "verifiers", "python_summary.json"), encoding="utf-8").read()
        require(res_skip.stdout != committed_py_raw, "--skip-lean-sync output matched committed python_summary.json!")
        c.ok_neg("Python --skip-lean-sync emits lean_data_sync_verified=false and does not match committed receipt")

        print("=== [C] Real Lean-Evaluated Synchronization & Safe Build-Dir Negative Controls ===")
        base_le = json.load(open(lean_export, encoding="utf-8"))
        for label, mut, pat in [
            ("s27_name_desync", lambda e: e["witness_s27_258"].__setitem__("name", "WRONG_NAME"), r"name mismatch"),
            ("s27_pivList_desync", lambda e: e["witness_s27_258"]["piv_edges"].__setitem__(0, 0), r"pivList"),
            ("s27_tetTree_desync", lambda e: e["witness_s27_258"]["tet_tree_vals"].__setitem__(0, [0, 0, 0, 0]), r"tetTree"),
            ("s27_edgeTree_desync", lambda e: e["witness_s27_258"]["edge_tree_vals"].__setitem__(0, [0, 0, 0, 0, 0]), r"edgeTree"),
            ("s27_trefDepth_desync", lambda e: e["witness_s27_258"]["tref_depth"].__setitem__(1, 999), r"trefDepthTree"),
            ("s27_linkCert_desync", lambda e: e["witness_s27_258"]["link_certs"][0]["tri_tets"].pop(), r"link_cert"),
            ("s57_pivList_desync", lambda e: e["witness_s57_576"]["piv_edges"].__setitem__(0, 0), r"pivList"),
            ("solid_torus_desync", lambda e: e["solid_torus_12v_27t"]["tets"].__setitem__(0, [0, 1, 3, 8]), r"SolidTorus\.lean"),
            ("c4c6_badTree_desync", lambda e: e["c4_join_c6"]["bad_tree_edges"].__setitem__(0, 0), r"badTreeList"),
        ]:
            mut_le = json.loads(json.dumps(base_le))
            mut(mut_le)
            le_p = os.path.join(tmp, f"le_{label}.json")
            json.dump(mut_le, open(le_p, "w", encoding="utf-8"))
            expect_fail([py, "-O", "-B", py_ver, "--root", root, "--lean-export", le_p], pat,
                        f"Lean-eval sync rejects {label}", c)

        # Safe --keep-build-dir guard: passing an existing directory must fail loudly and leave it untouched
        existing_keep = os.path.join(tmp, "existing_keep_dir")
        os.makedirs(existing_keep, exist_ok=True)
        sentinel_file = os.path.join(existing_keep, "sentinel.txt")
        open(sentinel_file, "w", encoding="utf-8").write("preserve-me\n")
        expect_fail(
            ["bash", lean_sh, "--export-only", os.path.join(tmp, "unused_export.json"),
             "--keep-build-dir", existing_keep],
            r"already exists|not be overwritten",
            "verify_lean.sh --keep-build-dir refuses existing directory and leaves sentinel intact",
            c,
        )
        require(os.path.isfile(sentinel_file) and open(sentinel_file, encoding="utf-8").read() == "preserve-me\n",
                "verify_lean.sh mutated or deleted existing --keep-build-dir!")

        # Live Lean 4.36.0 adversarial comment-bypass control:
        # Put the REAL solidTorusTets inside a Lean block comment while replacing the actual
        # `def solidTorusTets` with a mutated list, recompile ONLY SolidTorus + Non2LC3SphereCert,
        # evaluate ExportWitnessData.lean via Lean 4.36.0, and verify Python rejects the mismatch!
        tc_bin = resolve_lean_toolchain()
        require(tc_bin is not None, "Missing Lean 4.36.0 toolchain: cannot skip live comment-bypass control")
        require(lean_build_dir is not None and os.path.isdir(lean_build_dir),
                "Missing lean_build_dir: cannot skip live comment-bypass control")
        sb_cb = os.path.join(tmp, "lean_comment_bypass")
        shutil.copytree(lean_build_dir, sb_cb)
        st_lean = os.path.join(sb_cb, "Non2LC3SphereCert", "SolidTorus.lean")
        orig_st = open(st_lean, encoding="utf-8").read()
        m_st_def = re.search(r"def solidTorusTets : List Tet :=\s*\[.*?\]", orig_st, re.S)
        require(m_st_def is not None, "Could not locate solidTorusTets in SolidTorus.lean")
        real_block = m_st_def.group(0)
        spoofed = (
            "/- " + real_block + " -/\n"
            "def solidTorusTets : List Tet := [⟨0, 1, 2, 3⟩]"
        )
        tampered_st = orig_st[:m_st_def.start()] + spoofed + orig_st[m_st_def.end():]
        tampered_st = tampered_st.replace(
            "theorem solidTorus_verified : checkSolidTorus = true := by decide",
            "theorem solidTorus_verified : True := trivial",
        )
        open(st_lean, "w", encoding="utf-8").write(tampered_st)
        res_b = run_cmd([os.path.join(tc_bin, "lake"), "build", "Non2LC3SphereCert"], cwd=sb_cb)
        require(res_b.returncode == 0, f"Comment-bypass sandbox failed to rebuild: {(res_b.stdout + res_b.stderr)[-600:]}")
        res_e = run_cmd([os.path.join(tc_bin, "lake"), "env", os.path.join(tc_bin, "lean"),
                         "--run", "ExportWitnessData.lean"], cwd=sb_cb)
        require(res_e.returncode == 0, f"Comment-bypass ExportWitnessData failed: {res_e.stderr[:400]}")
        cb_export = os.path.join(tmp, "cb_export.json")
        open(cb_export, "w", encoding="utf-8").write(res_e.stdout)
        expect_fail([py, "-O", "-B", py_ver, "--root", root, "--lean-export", cb_export],
                    r"SolidTorus\.lean",
                    "Live Lean-eval sync defeats comment-spoofing bypass attack", c)

        print("=== [D] Axiom, NDJSON, & Kernel-Count Parser Negative Controls ===")
        chk_lean = os.path.join(root, "lean", "CheckAxioms.lean")
        thms = re.findall(r"^#print\s+axioms\s+(\S+)$", open(chk_lean, encoding="utf-8").read(), re.M)
        good_ax_log = os.path.join(tmp, "good_ax.log")
        open(good_ax_log, "w", encoding="utf-8").write(
            "\n".join(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in thms) + "\n"
        )
        expect_pass([py, "-O", "-B", ax_chk, chk_lean, good_ax_log], f"Axiom checker accepts valid {len(thms)}-theorem log", c)

        bad_ax1 = os.path.join(tmp, "bad_ax_sorry.log")
        open(bad_ax1, "w", encoding="utf-8").write(
            open(good_ax_log, encoding="utf-8").read().replace("Quot.sound", "sorryAx", 1)
        )
        expect_fail([py, "-O", "-B", ax_chk, chk_lean, bad_ax1], r"Forbidden axiom", "Axiom checker rejects sorryAx", c)

        bad_ax2 = os.path.join(tmp, "bad_ax_native.log")
        open(bad_ax2, "w", encoding="utf-8").write(
            open(good_ax_log, encoding="utf-8").read().replace("Quot.sound", "Lean.ofReduceBool", 1)
        )
        expect_fail([py, "-O", "-B", ax_chk, chk_lean, bad_ax2], r"Forbidden axiom", "Axiom checker rejects Lean.ofReduceBool", c)

        bad_ax3 = os.path.join(tmp, "bad_ax_missing.log")
        open(bad_ax3, "w", encoding="utf-8").write("\n".join(open(good_ax_log, encoding="utf-8").read().splitlines()[:-1]) + "\n")
        expect_fail([py, "-O", "-B", ax_chk, chk_lean, bad_ax3], r"Missing theorems", "Axiom checker rejects missing theorem", c)

        bad_nd = os.path.join(tmp, "bad.ndjson")
        open(bad_nd, "w", encoding="utf-8").write('{"meta":{"format":{"version":"3.1.0"}}}\n{"bad_key":1}\n')
        expect_fail([py, "-O", "-B", nd_chk, bad_nd, "Non2LC3SphereCert.s27_not_is2LC"], r"key|schema|meta|record|Unexpected",
                    "NDJSON validator rejects malformed record", c)

        nd_ok = os.path.join(tmp, "nd.log"); open(nd_ok, "w").write("unique_decls=2500, top_level=2300, ctors=100, recs=96, quots=4\n")
        na_ok = os.path.join(tmp, "na.log"); open(na_ok, "w").write("Checked 2500 declarations with no errors\n")
        cr_ok = os.path.join(tmp, "cr.log"); open(cr_ok, "w").write("con-ron: accepted 2300 declarations (--verified)\n")
        expect_pass(["bash", lean_sh, "--check-kernel-counts", nd_ok, na_ok, cr_ok], "Kernel-count checker accepts exact decomposition", c)
        cr_bad = os.path.join(tmp, "cr_bad.log"); open(cr_bad, "w").write("con-ron: accepted 2299 declarations (--verified)\n")
        expect_fail(["bash", lean_sh, "--check-kernel-counts", nd_ok, na_ok, cr_bad], r"MISMATCH", "Kernel-count checker rejects off-by-one con-ron count", c)

        print("=== [E] Manifest, Clone-Safety, & Zero-Exemption Text Hygiene Controls ===")
        manifest_path = os.path.join(root, "MANIFEST.sha256")
        require(os.path.isfile(manifest_path), "Missing MANIFEST.sha256")
        raw_m = open(manifest_path, "rb").read()
        require(b"\r" not in raw_m, "MANIFEST.sha256 contains CR bytes")
        lines = raw_m.decode("utf-8").splitlines()
        require(len(lines) > 0, "Empty MANIFEST.sha256")
        seen_rel = set()
        for line in lines:
            m = re.match(r"^([0-9a-f]{64})  (\S+)$", line)
            require(m is not None, f"Malformed MANIFEST line: {line!r}")
            digest, rel = m.groups()
            require(rel not in seen_rel, f"Duplicate MANIFEST entry: {rel}")
            seen_rel.add(rel)
            full = os.path.join(root, rel)
            st = os.lstat(full)
            require(stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode), f"Non-regular file: {rel}")
            require((st.st_mode & 0o002) == 0, f"World-writable permission on {rel}: {oct(st.st_mode)}")
            actual = hashlib.sha256(open(full, "rb").read()).hexdigest()
            require(actual == digest, f"SHA-256 mismatch for {rel}")
        c.ok_pos(f"MANIFEST.sha256 clean LF-only framing, permissions, and {len(seen_rel)}/{len(seen_rel)} exact hashes")

        # ZERO self-exemption hygiene scan of EVERY non-PDF file listed in MANIFEST.sha256
        # (INCLUDING audit/tamper_suite.py itself and lean/lean-toolchain!).
        scanned_text = 0
        for rel in sorted(seen_rel):
            if rel.endswith(".pdf"):
                continue
            txt = open(os.path.join(root, rel), encoding="utf-8").read()
            scanned_text += 1
            check_text_hygiene(txt, rel)
        c.ok_pos(f"Zero-exemption manifest text hygiene scan ({scanned_text} files including tamper_suite.py)")

        val_sh = os.path.join(root, "verify_all.sh")
        require(os.path.isfile(val_sh), "Missing verify_all.sh")
        sb_m = os.path.join(tmp, "m_clean")
        shutil.copytree(root, sb_m)
        expect_pass(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    "verify_all.sh --check-manifest-only passes on clean copy", c)

        os.makedirs(os.path.join(sb_m, ".git", "objects"), exist_ok=True)
        open(os.path.join(sb_m, ".git", "HEAD"), "w").write("ref: refs/heads/main\n")
        readme_p = os.path.join(sb_m, "README.md")
        os.chmod(readme_p, 0o664)
        expect_pass(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    "Manifest gate accepts public git clone (.git/) and umask 002 (0664)", c)
        shutil.rmtree(os.path.join(sb_m, ".git"))
        os.chmod(readme_p, 0o644)

        env_bad = dict(os.environ, EXPECTED_MANIFEST_SHA256="0" * 64)
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"EXPECTED_MANIFEST_SHA256|mismatch", "Manifest gate rejects wrong EXPECTED_MANIFEST_SHA256", c, env=env_bad)

        open(os.path.join(sb_m, "extra.txt"), "w").write("rogue\n")
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"inventory|extra|mismatch|unlisted", "Manifest gate rejects extra untracked file", c)
        os.remove(os.path.join(sb_m, "extra.txt"))

        os.symlink("README.md", os.path.join(sb_m, "rogue_link"))
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"symlink", "Manifest gate rejects injected symlink", c)
        os.remove(os.path.join(sb_m, "rogue_link"))

        os.chmod(readme_p, 0o666)
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"perm|writable|mode", "Manifest gate rejects world-writable file (0666)", c)
        os.chmod(readme_p, 0o644)

        data_dir_sb = os.path.join(sb_m, "data")
        os.chmod(data_dir_sb, 0o1755)
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"special mode|mode", "Manifest gate rejects directory with special mode bit (1755)", c)
        os.chmod(data_dir_sb, 0o755)

        open(readme_p, "a").write(" ")
        expect_fail(["bash", os.path.join(sb_m, "verify_all.sh"), "--check-manifest-only"],
                    r"sha|hash|mismatch", "Manifest gate rejects mutated file content", c)

        print("=== [F] PDF Decompressed Flate-Stream & Kerning-Joined Hygiene Scan ===")
        pdf_path = os.path.join(root, "paper", "non_2lc_3sphere_cert.pdf")
        require(os.path.isfile(pdf_path), "Missing paper/non_2lc_3sphere_cert.pdf")
        n_streams = scan_pdf_hygiene(pdf_path)
        c.ok_pos(f"PDF deep Flate-stream & kerning-joined hygiene scan ({n_streams} decompressed streams)")

        kerned_stream = (
            b"BT /F1 12 Tf [(" + b"/" + b") 10 (Us) -15 (ers" + b"/" + b") 5 (ex) 8 (ample)] TJ ET"
        )
        bad_pdf = os.path.join(tmp, "kerned_bad.pdf")
        open(bad_pdf, "wb").write(make_synthetic_pdf_with_stream(kerned_stream))
        caught_kern = False
        try:
            scan_pdf_hygiene(bad_pdf)
        except RuntimeError as exc:
            if "Hygiene violation" in str(exc):
                caught_kern = True
        require(caught_kern, "PDF hygiene scanner failed to catch kerned TJ-split forbidden text!")
        c.ok_neg("PDF hygiene scanner rejects kerned TJ-split forbidden path inside Flate stream")

        kerned_marker = b"BT /F1 10 Tf [(T) 12 (O) -8 (D) 15 (O)] TJ ET"
        bad_pdf2 = os.path.join(tmp, "kerned_marker.pdf")
        open(bad_pdf2, "wb").write(make_synthetic_pdf_with_stream(kerned_marker))
        caught_kern2 = False
        try:
            scan_pdf_hygiene(bad_pdf2)
        except RuntimeError as exc:
            if "Hygiene violation" in str(exc):
                caught_kern2 = True
        require(caught_kern2, "PDF hygiene scanner failed to catch kerned TJ-split marker!")
        c.ok_neg("PDF hygiene scanner rejects kerned TJ-split marker inside Flate stream")

        caught_bidi = False
        try:
            check_text_hygiene("clean text " + chr(0x202E) + " hidden", "synthetic_bidi")
        except RuntimeError as exc:
            if "Hygiene violation" in str(exc):
                caught_bidi = True
        require(caught_bidi, "Text hygiene scanner failed to catch invisible/bidi Unicode!")
        c.ok_neg("Text hygiene scanner rejects invisible/bidi Unicode control characters")

        caught_review = False
        try:
            check_text_hygiene("residual " + "MAJ" + "OR-4 label", "synthetic_review_label")
        except RuntimeError as exc:
            if "Hygiene violation" in str(exc):
                caught_review = True
        require(caught_review, "Text hygiene scanner failed to catch residual review label!")
        c.ok_neg("Text hygiene scanner rejects residual internal review labels")

    require(
        c.passed == EXPECTED_TOTAL_CONTROLS
        and c.pos == EXPECTED_POS_CONTROLS
        and c.neg == EXPECTED_NEG_CONTROLS,
        f"Expected exact {EXPECTED_TOTAL_CONTROLS} controls "
        f"({EXPECTED_POS_CONTROLS} pos, {EXPECTED_NEG_CONTROLS} neg), "
        f"got {c.passed} ({c.pos} pos, {c.neg} neg)",
    )
    print(f"\nTAMPER_SUITE_SUMMARY: {c.passed} controls passed ({c.pos} positive, {c.neg} negative).")


if __name__ == "__main__":
    main()
