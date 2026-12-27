# Explicit Machine-Checked Non-2-LC Triangulated 3-Spheres

This self-contained, read-only verification archive certifies the negative resolution of the open problem—going back to Mogami's (1995, p. 161) weaker conjecture that all triangulated $3$-spheres lie in his class, and reiterated in Durhuus–Pavelka (2026)—asking whether every triangulated $3$-sphere is $2$-locally constructible ($2$-LC, or Mogami), together with a universal meridional-rank and combinatorial $\mathbb{F}_3$ link-distance obstruction, two explicit machine-checked non-$2$-LC triangulated $3$-spheres, an explicit $12$-vertex solid torus generating an infinite family, and a formal proof of fixed-tree greedy confluence and exact completion equivalence paired with a tree-dependence separation on $C_4 * C_6$.

> **Prior-art note:** Georgakopoulos, Haslegrave, and Larsson Danielsson (*Random Structures & Algorithms* 69 (2026), no. 4, `doi:10.1002/rsa.70090`; `arXiv:2409.00235`) remark in passing that *"even for $d=3$ (where these are also known as Mogami spheres), not all spheres are 2-LC [5]"*, where `[5]` cites Benedetti (2017). However, Benedetti (2017) constructs non-Mogami $3$-balls and proves that every Mogami pseudomanifold is simply connected (excluding closed non-simply-connected $3$-manifolds), not non-$2$-LC $3$-spheres; Durhuus–Pavelka (November 2026, `arXiv:2611.16518`) explicitly state that no non-$2$-LC triangulated $3$-sphere was known.

## Summary of Certified Results

1. **Theorem 1.1 (Universal Meridional-Rank Link-Distance Obstruction):**
   Extending the $1$-LC knot-complexity obstruction of Lickorish (1991) and Benedetti–Ziegler (2011) to $2$-LC triangulations: for any $2$-LC triangulated $3$-sphere $S$ and any embedded polygonal link $L \subset S^{(1)}$,
   $$\operatorname{rank}\pi_1(S \setminus L) \le \operatorname{mrank}(L) \le \sum_{v \in V(L)} \operatorname{dist}_{\operatorname{lk}_S(v)}(v^-, v^+).$$
2. **Theorem 1.2 (Purely Combinatorial $\mathbb{F}_3$ Obstruction; Certificate Form Lean 4 Kernel-Checked):**
   For any $2$-LC triangulated $3$-sphere $S$ and embedded polygonal link $L \subset S^{(1)}$, $\dim_{\mathbb{F}_3}\mathcal{C}(S, L) \le \sum_{v \in V(L)} d(v)$. More generally, `not_is2LC_of_f3_certificate` proves unconditionally in zero-dependency Lean 4.36.0 that any finite dual complex admitting a valid $\mathbb{F}_3$ obstruction certificate of excess dimension $k > B$ is not $2$-LC—requiring zero topological axioms. The Euler-formula step turning an arbitrary triangulated $3$-sphere into such a finite certificate is proved analytically in Section 4 of the manuscript (not formalized in Lean).
3. **Theorem 1.3 (Explicit Compact and High-Margin Non-$2$-LC Triangulated $3$-Spheres; Lean 4 Kernel-Checked):**
   - **Compact witness `S27_258`** (`data/witness_s27_258.json`, `WitnessS27.lean`): $f$-vector `(27, 285, 516, 258)`, $\chi = 0$, orientable, all `27` vertex links triangulated $S^2$, `265`-move zero-`1-4` simplicial Pachner reduction (`22` `4-1`, `215` `3-2`, `28` `2-3`) to $\partial\Delta^4$, empty $3$-cycle knot `L = [0, 1, 2]` with vertex-link distances `(2, 2, 2)` (budget `B = 6`). Lean certifies `k = 7` linearly independent certificate vectors against budget `B = 6` (proving `¬ Is2LC (complexOfTets 27 s27Tets)` unconditionally in `s27_not_is2LC`, `s27_complex_eq`), while the C++17 and Python exact verifiers independently verify the finite dual-polygon affine equations, $S_3$ holonomies, and exact $\mathbb{F}_3$ nullspace dimension `7` ($\dim H^1_{\mathrm{tw}} = 6$, coinciding with $\dim_{\mathbb{F}_3}\mathcal{C}(S, L)$ via the dual-cell presentation of Section 4). This establishes the explicit upper bound **$\le 27$ vertices and $\le 258$ tetrahedra** on the smallest non-$2$-LC triangulated $3$-sphere (compare Benedetti–Lutz's `18`-vertex, `125`-tetrahedron non-$1$-LC $3$-sphere $S_{18,125}$ and Benedetti–Menara's `17`-vertex, `105`-tetrahedron non-$1$-LC $3$-sphere $S_{17}$ in `arXiv:2611.39748`); determining the exact minimum remains open.
   - **High-margin witness `S57_576`** (`data/witness_s57_576.json`, `WitnessS57.lean`): $f$-vector `(57, 633, 1152, 576)`, $\chi = 0$, orientable, all `57` vertex links triangulated $S^2$, `505`-move zero-`1-4` simplicial Pachner reduction (`52` `4-1`, `434` `3-2`, `19` `2-3`) to $\partial\Delta^4$, empty $3$-cycle knot `L = [0, 1, 2]` with vertex-link distances `(2, 2, 2)` (budget `B = 6`). Lean certifies `k = 10` linearly independent certificate vectors against budget `B = 6` (proving `¬ Is2LC (complexOfTets 57 s57Tets)` unconditionally in `s57_not_is2LC`, `s57_complex_eq`), while the C++17 and Python exact verifiers independently verify the finite dual-polygon affine equations, $S_3$ holonomies, and exact $\mathbb{F}_3$ nullspace dimension `10` ($\dim H^1_{\mathrm{tw}} = 9$, coinciding with $\dim_{\mathbb{F}_3}\mathcal{C}(S, L)$ via Section 4).
4. **Theorem 1.4 (Infinite Family via Explicit 12-Vertex Solid Torus):**
   `data/solid_torus_12v_27t.json` / `SolidTorus.lean` (`solidTorus_verified`) kernel-checks the combinatorial counts (`12` vertices, `48` edges, `63` triangles: `18` boundary, `45` interior; `27` tetrahedra), full boundary subcomplex on `{3..11}`, core $S^2$ vertex links, and exact core vertex-link distances `(2, 2, 2)` of the explicit staircase triangulation of $C_3 \times (c * C_3) \cong S^1 \times D^2$. Combined with knot-exterior triangulation and a two-layer simplicial PL collar interpolation (Rourke–Sanderson, Chapter 2), every tame knot $K \subset S^3$ with $\operatorname{rank}\pi_1(S^3 \setminus K) \ge 7$ (in particular every connected sum $\#^m 3_1$ with $m \ge 6$) yields a non-$2$-LC triangulated $3$-sphere.
5. **Theorem 1.5 (Fixed-Tree Greedy Confluence & Global Tree-Dependence on $C_4 * C_6$; Lean 4 Kernel-Checked):**
   Greedy closure is reachable (`greedyClosure_reachable`), closed (`greedyClosure_closed`), maximal (`greedyClosure_maximal`), and decides fixed-tree $2$-LC completion exactly (`tree_completes_iff_greedyClosure_full`). On $C_4 * C_6$ (`data/c4_join_c6.json`, `TreeDependence.lean`, `10` vertices, `24` tetrahedra, `48` dual edges derived directly from `c4c6Tets`, orientable with all `10` vertex links $S^2$ in `c4c6_manifold_s2_links` and an `11`-move zero-`1-4` Pachner reduction to $\partial\Delta^4$ in `c4c6_is_pl_3sphere`), the alternating Hamiltonian-path spanning tree stalls at `23/48` (`badTree_cannot_complete_2LC`) while the row-path spanning tree completes all `48/48` triangles legally (`c4c6_is2LC`).

## Quick Verification

Run the complete read-only four-layer clean-room verification pipeline:

```bash
./verify_all.sh
```

To verify against a pinned manifest digest:

```bash
EXPECTED_MANIFEST_SHA256="<64-hex-sha256>" ./verify_all.sh
```

**Public `git clone` and permissions note:** `verify_all.sh` ignores a top-level `.git/` directory so a cloned repository passes verification out of the box. Expected permissions are standard non-world-writable modes (`0644`/`0664` for data/source files and `0755`/`0775` for scripts and directories, supporting both umask `022` and `002`); world-writable files or directories, special mode bits (setuid/setgid/sticky) on files or directories, symlinks, FIFOs, and extra untracked files outside `.git/` are rejected.

## Prerequisites & Tested Tool Versions

Layer 1 (`lean/verify_lean.sh`) resolves its Lean toolchain directory via the environment variable `LEAN_TOOLCHAIN_BIN` (falling back to `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`) and requires all six executables (`lean`, `lake`, `leanchecker`, `leanexport`, `nanoda_bin`, `con-ron`) to reside in that directory. On each run, `lean/verify_lean.sh` logs the runtime SHA-256 digest of every executable.

| Executable / Component | Source & Tested Version | Role |
|---|---|---|
| `lean`, `lake` | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7`, `arm64-apple-darwin24.6.0`) | Layer 1 primary build (`lake --wfail build`) & Lean-evaluated export (`ExportWitnessData.lean`) |
| `leanchecker` | `leanprover/lean4checker` (built against `v4.36.0`) | Layer 1 Run 2 fresh official kernel replay (`leanchecker --fresh -v`) |
| `leanexport` | `leanprover/lean4export` (NDJSON format `3.1.0`, built against `v4.36.0`) | Layer 1 structural NDJSON export for independent Rust kernels |
| `nanoda_bin` | `ammkrn/nanoda_lib` (Rust kernel compatible with `v4.36.0` NDJSON) | Layer 1 Run 3 independent Rust proof kernel (`2,854` declarations) |
| `con-ron` | Verified Rust port of `con-leche` (`--verified --jobs=2`) | Layer 1 Run 4 independent verified Rust kernel (`2,605` top-level declarations) |
| C++17 compiler (`CXX_BIN`, `clang++` or `g++`) | Apple clang `21.0.0` (`-O3` & ASan/UBSan) | Layer 2 standalone zero-float C++17 verifier |
| Python 3 (`PYTHON_BIN`, stdlib only) | Python `3.10+` required (tested `3.13.18`) | Layer 2 independent verifier, Lean-evaluated sync, Layer 3 tamper suite |
| Tectonic (`TECTONIC_BIN`) | Tectonic `0.17.0` (bundle `default_bundle_v33`, digest `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`) | Layer 4 deterministic 2/2 bit-exact PDF build (`--keep-logs`, 0 warnings) |

Reference `arm64-apple-darwin` SHA-256 digests of the six tested Layer 1 binaries (printed at runtime by `lean/verify_lean.sh`):
- `lean`: `a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e`
- `lake`: `a0e516de0ba03a26cb90c80f06666022ef9de3f0943f8b26e9b902d229b43ebe`
- `leanchecker`: `30ef5b70a29002c8835d6a44979876daad8c75380b7a95c05720750f403a0092`
- `leanexport`: `f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897`
- `nanoda_bin`: `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`
- `con-ron`: `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3`

## Directory Structure

- `data/` — Frozen canonical JSON datasets (`witness_s27_258.json`, `witness_s57_576.json`, `solid_torus_12v_27t.json`, `c4_join_c6.json`).
- `lean/` — Pure zero-Mathlib Lean 4.36.0 library (`Non2LC3SphereCert`, 10 standalone modules, `4,419` library lines, `59` audited headline theorems), `ExportWitnessData.lean` for real Lean-evaluated constant synchronization, and 3-kernel `verify_lean.sh`.
- `verifiers/` — Standalone zero-float C++17 verifier (`verify_non2lc_cpp.cpp`), independent pure-Python verifier with strict integer-only JSON decoding and Lean-evaluated sync (`verify_non2lc_python.py`), and strict Lean axiom/NDJSON validators (`check_axioms_output.py`, `check_ndjson_export.py`).
- `receipts/verifiers/` — Canonical deterministic verification receipts (`cpp17_summary.json`, `python_summary.json`).
- `audit/` — 125-control (`14` positive, `111` negative) adversarial tamper, manifest security, and zero-exemption generic public text/Unicode + kerning-joined PDF hygiene suite (`tamper_suite.py`).
- `paper/` — Complete LaTeX manuscript (`non_2lc_3sphere_cert.tex`) and deterministically built PDF (`non_2lc_3sphere_cert.pdf`).
- `MANIFEST.sha256`, `verify_all.sh`, `AUTHORS.md`, `CITATION.cff`, `LICENSE` — Integrity manifest, end-to-end verifier, authorship & AI disclosure, citation metadata, and MIT license.
