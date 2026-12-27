#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Independent zero-float pure-stdlib Python verifier for Non-2-LC 3-Sphere Certificates.

Verifies from scratch (zero floats, zero bare asserts, safe under `python3 -O -B`):
  1. Compact explicit witness (`data/witness_s27_258.json`) and high-margin witness
     (`data/witness_s57_576.json`):
       - Pure 3D simplicial complex, f-vector, chi=0, exact dual graph, orientability,
         all vertex links triangulated 2-spheres (chi=2, connected, cyclic vertex links);
       - Exact simplicial Pachner reduction (4-1, 3-2, 2-3; zero 1-4) to partial(Delta^4);
       - Empty 3-cycle knot L=[0,1,2] and exact BFS vertex-link distances (2,2,2);
       - Purely combinatorial F_3 certificate (T_ref spanning tree, edge signs s_e,
         marked pairs, local parallel sign potentials q, local corner potentials y^{(j)},
         T_ref-normalization, k x k pivot identity matrix);
       - Independent Gaussian elimination over F_3 confirming exact nullspace dimension
         (7 > 6 and 10 > 6), exact twisted H^1 dimension (6 and 9), AND direct S_3
         permutation multiplication around every dual 2-cell (reflection on L, id off L).
  2. Explicit 12-vertex, 27-tetrahedron solid torus (`data/solid_torus_12v_27t.json`):
       - 12 vertices, 48 edges, 63 triangles (18 boundary, 45 interior), 27 tetrahedra,
         full boundary subcomplex, core links S^2, empty core distances (2,2,2).
  3. Explicit C_4 * C_6 tree-dependence counterexample (`data/c4_join_c6.json`):
       - 10 vertices, 24 tetrahedra, 48 triangles, all 10 links S^2;
       - Bad tree (23 edges): spanning tree, greedy 2-LC closure = 23/48 (stuck);
       - Good tree (23 edges): spanning tree, greedy 2-LC closure = 48/48 (2-LC).
  4. Exact structural Lean-vs-data synchronization across WitnessS27.lean, WitnessS57.lean,
     SolidTorus.lean, and TreeDependence.lean.
"""

import argparse
import hashlib
import json
import os
import sys
from collections import defaultdict, deque
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def _reject_float(s):
    raise RuntimeError(f"Floating-point literal rejected in zero-float verifier: {s!r}")


def _reject_constant(s):
    raise RuntimeError(f"Non-finite JSON constant rejected in zero-float verifier: {s!r}")


def _no_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise RuntimeError(f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def _reject_booleans_and_non_ints(val, ctx="root"):
    if isinstance(val, bool):
        raise RuntimeError(f"Boolean literal rejected where integer/data expected at {ctx}")
    if isinstance(val, float):
        raise RuntimeError(f"Floating-point value rejected at {ctx}")
    if isinstance(val, list):
        for idx, item in enumerate(val):
            _reject_booleans_and_non_ints(item, f"{ctx}[{idx}]")
    elif isinstance(val, dict):
        for k, v in val.items():
            _reject_booleans_and_non_ints(v, f"{ctx}.{k}")


def load_json_strict(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(
            f,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_duplicate_keys,
        )
    _reject_booleans_and_non_ints(data, os.path.basename(path))
    return data


def require_int(val, label):
    require(type(val) is int, f"Expected exact integer for {label}, got {type(val).__name__}")
    return val


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_vertex_link_s2(tets, v):
    lk_tris = []
    lk_tri_set = set()
    lk_verts = set()
    lk_edge_tris = defaultdict(list)
    lk_v_opp = defaultdict(list)
    for t in tets:
        if v not in t:
            continue
        lt = tuple(x for x in t if x != v)
        require(len(lt) == 3 and lt not in lk_tri_set, f"Invalid link triangle at v={v}")
        lk_tri_set.add(lt)
        lk_tris.append(lt)
        a, b, c = lt
        lk_verts.update(lt)
        lk_edge_tris[(a, b)].append(lt)
        lk_edge_tris[(b, c)].append(lt)
        lk_edge_tris[(a, c)].append(lt)
        lk_v_opp[a].append((b, c))
        lk_v_opp[b].append((a, c))
        lk_v_opp[c].append((a, b))
    require(len(lk_tris) > 0, f"Empty link at v={v}")
    for e, ts in lk_edge_tris.items():
        require(len(ts) == 2, f"Link edge {e} at v={v} has {len(ts)} incident tris (expected 2)")
    for u in lk_verts:
        adj_u = defaultdict(list)
        for x, y in lk_v_opp[u]:
            adj_u[x].append(y)
            adj_u[y].append(x)
        require(len(adj_u) >= 3 and all(len(nbs) == 2 for nbs in adj_u.values()),
                f"Vertex {u} in lk({v}) is not a 2-regular cycle of length >= 3")
        start = min(adj_u.keys())
        seen = {start}
        q = deque([start])
        while q:
            cur = q.popleft()
            for nxt in adj_u[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        require(len(seen) == len(adj_u), f"Disconnected link of {u} in lk({v})")
    adj = defaultdict(set)
    for a, b in lk_edge_tris:
        adj[a].add(b)
        adj[b].add(a)
    start = min(lk_verts)
    seen = {start}
    q = deque([start])
    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    require(len(seen) == len(lk_verts), f"Disconnected lk({v})")
    chi = len(lk_verts) - len(lk_edge_tris) + len(lk_tris)
    require(chi == 2, f"chi(lk({v})) = {chi} != 2")
    return adj


def bfs_dist(adj, src, dst):
    if src == dst:
        return 0
    seen = {src}
    q = deque([(src, 0)])
    while q:
        u, d = q.popleft()
        for w in adj[u]:
            if w == dst:
                return d + 1
            if w not in seen:
                seen.add(w)
                q.append((w, d + 1))
    raise RuntimeError(f"No path between {src} and {dst} in vertex link")


def gf3_rref_nullspace(rows, ncols):
    mat = [[v % 3 for v in r] for r in rows]
    m = len(mat)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = 1 if mat[r][c] == 1 else 2
        if inv != 1:
            mat[r] = [(x * inv) % 3 for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                row_r = mat[r]
                row_i = mat[i]
                for j in range(c, ncols):
                    if row_r[j]:
                        row_i[j] = (row_i[j] - fac * row_r[j]) % 3
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = (-mat[row_idx][fc]) % 3
        basis.append(vec)
    return len(piv_cols), basis


def verify_pachner_replay(tets_init, moves):
    active = set(tets_init)
    require(len(active) == len(tets_init), "Duplicate initial tets")
    counts = {"4-1": 0, "3-2": 0, "2-3": 0}
    for step, mv in enumerate(moves):
        kind = mv.get("move")
        require(kind in counts, f"Disallowed Pachner move kind at step {step}: {kind!r}")
        counts[kind] += 1
        if kind == "4-1":
            v = mv["vertex"]
            nt = tuple(sorted(mv["new_tet"]))
            require(len(nt) == 4 and len(set(nt)) == 4 and v not in nt, f"Bad 4-1 params at {step}")
            require(nt not in active, f"4-1 simplicial violation (new_tet exists) at {step}")
            star = [t for t in active if v in t]
            expected = {tuple(sorted((v,) + f)) for f in combinations(nt, 3)}
            require(len(star) == 4 and set(star) == expected, f"4-1 bad star at {step}")
            for t in expected:
                active.remove(t)
            active.add(nt)
        elif kind == "3-2":
            u, v = sorted(mv["edge"])
            ntri = tuple(sorted(mv["new_tri"]))
            require(u < v and len(ntri) == 3 and len(set(ntri)) == 3 and u not in ntri and v not in ntri,
                    f"Bad 3-2 params at {step}")
            require(all(not set(ntri).issubset(t) for t in active),
                    f"3-2 simplicial violation (new_tri exists) at {step}")
            star = [t for t in active if u in t and v in t]
            expected = {tuple(sorted((u, v) + e)) for e in combinations(ntri, 2)}
            require(len(star) == 3 and set(star) == expected, f"3-2 bad star at {step}")
            for t in expected:
                active.remove(t)
            active.add(tuple(sorted((u,) + ntri)))
            active.add(tuple(sorted((v,) + ntri)))
        elif kind == "2-3":
            tri = tuple(sorted(mv["tri"]))
            u, v = sorted(mv["new_edge"])
            require(u < v and len(tri) == 3 and len(set(tri)) == 3 and u not in tri and v not in tri,
                    f"Bad 2-3 params at {step}")
            require(all(not (u in t and v in t) for t in active),
                    f"2-3 simplicial violation (new_edge exists) at {step}")
            star = [t for t in active if set(tri).issubset(t)]
            expected = {tuple(sorted((u,) + tri)), tuple(sorted((v,) + tri))}
            require(len(star) == 2 and set(star) == expected, f"2-3 bad star at {step}")
            for t in expected:
                active.remove(t)
            for e in combinations(tri, 2):
                active.add(tuple(sorted((u, v) + e)))
    require(len(active) == 5, f"Final complex has {len(active)} tets != 5")
    verts = sorted({x for t in active for x in t})
    require(len(verts) == 5, f"Final complex has {len(verts)} verts != 5")
    expected_d4 = {tuple(f) for f in combinations(verts, 4)}
    require(active == expected_d4, "Final 5 tets are NOT partial(Delta^4)")
    return counts


def verify_witness_json(path):
    d = load_json_strict(path)
    V = require_int(d["num_verts"], "num_verts")
    T = require_int(d["num_tets"], "num_tets")
    E = require_int(d["num_edges"], "num_edges")
    k = require_int(d["k"], "k")
    L = d["knot_L"]
    tets = [tuple(t) for t in d["tets"]]
    require(len(tets) == T and E == 2 * T, f"{d['name']}: bad counts")
    for i, t in enumerate(tets):
        require(len(t) == 4 and 0 <= t[0] < t[1] < t[2] < t[3] < V, f"Bad tet {i}")
        if i > 0:
            require(tets[i - 1] < t, f"Tets not strictly sorted at {i}")

    verts = set()
    edges = set()
    tri_to_tets = defaultdict(list)
    edge_to_tets = defaultdict(list)
    for tid, t in enumerate(tets):
        verts.update(t)
        for e in combinations(t, 2):
            edges.add(e)
            edge_to_tets[e].append(tid)
        for tr in combinations(t, 3):
            tri_to_tets[tr].append(tid)
    require(verts == set(range(V)), "Vertices are not 0..V-1")
    require(len(tri_to_tets) == E, "Triangle count mismatch")
    require(all(len(ts) == 2 for ts in tri_to_tets.values()), "Not every triangle in exact 2 tets")
    f_vec = [V, len(edges), E, T]
    require(f_vec == d["f_vector"], f"f_vector mismatch: {f_vec} != {d['f_vector']}")
    require(f_vec[0] - f_vec[1] + f_vec[2] - f_vec[3] == 0, "chi != 0")

    # Verify dual_edges match exact sorted tri_to_tets
    sorted_tris = sorted(tri_to_tets.keys())
    dual_edges = [tuple(de) for de in d["dual_edges"]]
    require(len(dual_edges) == E, "dual_edges length mismatch")
    tri_idx = {}
    for eid, (u, v, a, b, c) in enumerate(dual_edges):
        tr = (a, b, c)
        require(tr == sorted_tris[eid], f"dual_edges[{eid}] triangle mismatch")
        t1, t2 = sorted(tri_to_tets[tr])
        require((u, v) == (t1, t2), f"dual_edges[{eid}] endpoints mismatch")
        tri_idx[tr] = eid

    # Connected dual graph + orientability
    dual_adj = defaultdict(list)
    for eid, (u, v, a, b, c) in enumerate(dual_edges):
        dual_adj[u].append((v, (a, b, c), eid))
        dual_adj[v].append((u, (a, b, c), eid))
    orient = {0: 0}
    q = deque([0])
    while q:
        u = q.popleft()
        tu = tets[u]
        for w, tr, _ in dual_adj[u]:
            tw = tets[w]
            iu = [i for i in range(4) if tu[i] not in tr][0]
            iw = [i for i in range(4) if tw[i] not in tr][0]
            req = orient[u] ^ (1 if (iu + iw) % 2 == 0 else 0)
            if w not in orient:
                orient[w] = req
                q.append(w)
            else:
                require(orient[w] == req, "Complex is not orientable")
    require(len(orient) == T, "Dual graph not connected")
    require([orient[t] for t in range(T)] == d["orient_bits"], "orient_bits mismatch")

    # All V vertex links are S^2
    link_adjs = {}
    for v in range(V):
        link_adjs[v] = verify_vertex_link_s2(tets, v)

    # Knot L = [0,1,2] empty 3-cycle & distances (2,2,2)
    require(L == [0, 1, 2], f"Expected L=[0,1,2], got {L}")
    L_edges = {(0, 1), (1, 2), (0, 2)}
    require(all(e in edges for e in L_edges), "Missing knot edge")
    require((0, 1, 2) not in tri_to_tets, "L is a filled triangle")
    dists = [
        bfs_dist(link_adjs[0], 1, 2),
        bfs_dist(link_adjs[1], 0, 2),
        bfs_dist(link_adjs[2], 0, 1),
    ]
    require(dists == [2, 2, 2], f"Expected link distances [2,2,2], got {dists}")

    # Pachner reduction to partial(Delta^4)
    pachner_counts = verify_pachner_replay(tets, d["pachner_moves"])

    # Dual cycles around every primal edge
    edge_dual_cycles = {}
    for e, ts in edge_to_tets.items():
        ts_set = set(ts)
        cyc_adj = defaultdict(list)
        for tid in ts:
            for nb, tr, eid in dual_adj[tid]:
                if nb in ts_set and e[0] in tr and e[1] in tr:
                    cyc_adj[tid].append((nb, eid))
        require(all(len(nbs) == 2 for nbs in cyc_adj.values()), f"Non-cycle edge link for {e}")
        start = min(ts)
        cyc_tets = [start]
        cyc_eids = []
        prev = None
        cur = start
        while True:
            nbs = cyc_adj[cur]
            nxt, eid = nbs[0] if nbs[0][0] != prev else nbs[1]
            cyc_eids.append(eid)
            if nxt == start:
                break
            cyc_tets.append(nxt)
            prev, cur = cur, nxt
        require(len(cyc_tets) == len(ts), f"Disconnected edge link for {e}")
        edge_dual_cycles[e] = (cyc_tets, cyc_eids)

    # Verify s_bits around every primal edge
    s_bits = d["s_bits"]
    require(len(s_bits) == E and all(b in (0, 1) for b in s_bits), "Bad s_bits")
    s_vals = [-1 if b else 1 for b in s_bits]
    for e, (_, cyc_eids) in edge_dual_cycles.items():
        parity = 0
        for eid in cyc_eids:
            parity ^= s_bits[eid]
        require(parity == (1 if e in L_edges else 0), f"Sign holonomy failed at edge {e}")

    # Verify T_ref spanning tree
    tref_par = d["tref_parent"]
    tref_dep = d["tref_depth"]
    require(len(tref_par) == T and len(tref_dep) == T and tref_dep[0] == 0, "Bad T_ref root")
    require(isinstance(tref_par[0], list) and len(tref_par[0]) == 2 and tref_par[0] == [-1, -1],
            f"Bad T_ref root parent sentinel (expected [-1, -1], got {tref_par[0]!r})")
    tref_eids = set()
    for t in range(1, T):
        require(isinstance(tref_par[t], list) and len(tref_par[t]) == 2,
                f"Bad T_ref parent pair length at {t}")
        p, eid = tref_par[t]
        require(0 <= p < T and 0 <= eid < E and tref_dep[p] < tref_dep[t], f"Bad T_ref at {t}")
        u, v, _, _, _ = dual_edges[eid]
        require((u == p and v == t) or (u == t and v == p), f"Bad T_ref edge at {t}")
        tref_eids.add(eid)
    require(len(tref_eids) == T - 1, "T_ref edge count != T - 1")

    # Verify marked triples & q_corner
    raw_marked = d["marked"]
    require(len(raw_marked) == 6 and k > 6, f"Bad budget/dimension: B={len(raw_marked)}, k={k}")
    marked = []
    for idx_m, m in enumerate(raw_marked):
        require(isinstance(m, list) and len(m) == 3, f"Bad marked triple length at {idx_m}")
        marked.append(tuple(m))
    marked_at = defaultdict(set)
    for mv, mT, me in marked:
        require(0 <= me < E, "Marked edge out of range")
        u, v, a, b, c = dual_edges[me]
        require(mv in (a, b, c) and mT in (u, v), f"Invalid marked triple {(mv, mT, me)}")
        marked_at[mv].add(me)

    q_corner = d["q_corner"]
    require(len(q_corner) == 4 * T and all(b in (0, 1) for b in q_corner), "Bad q_corner")
    corner_of = {}
    for tid, tet in enumerate(tets):
        for ci, v in enumerate(tet):
            corner_of[(v, tid)] = 4 * tid + ci
    for eid, (u, v, a, b, c) in enumerate(dual_edges):
        for w in (a, b, c):
            w_bit = 1 if eid in marked_at[w] else 0
            require(q_corner[corner_of[(w, v)]] == (q_corner[corner_of[(w, u)]] ^ s_bits[eid] ^ w_bit),
                    f"q_corner failed at eid={eid}, w={w}")

    # Verify basis_y_corners consistency, T_ref normalization, piv_edges identity, AND direct S_3 check!
    basis_y = d["basis_y_corners"]
    piv_edges = d["piv_edges"]
    require(len(basis_y) == k and len(piv_edges) == k, "Bad basis/pivots length")

    def d3_perm(s_val, x_val):
        return tuple((s_val * z + x_val) % 3 for z in range(3))

    def perm_mul(p1, p2):
        return tuple(p1[p2[z]] for z in range(3))

    def perm_inv(p):
        inv = [0, 0, 0]
        for i, v in enumerate(p):
            inv[v] = i
        return tuple(inv)

    ID = (0, 1, 2)
    basis_x = []
    for j in range(k):
        yc = basis_y[j]
        require(len(yc) == 4 * T and all(v in (0, 1, 2) for v in yc), f"Bad y_corner for basis {j}")
        x_vec = [0] * E
        for eid, (u, v, a, b, c) in enumerate(dual_edges):
            sv = s_vals[eid]
            xa = (yc[corner_of[(a, v)]] - sv * yc[corner_of[(a, u)]]) % 3
            xb = (yc[corner_of[(b, v)]] - sv * yc[corner_of[(b, u)]]) % 3
            xc = (yc[corner_of[(c, v)]] - sv * yc[corner_of[(c, u)]]) % 3
            require(xa == xb and xa == xc, f"Corner potential mismatch at j={j}, eid={eid}")
            x_vec[eid] = xa
        for eid in tref_eids:
            require(x_vec[eid] == 0, f"Basis {j} nonzero on T_ref edge {eid}")
        # Direct S_3 permutation multiplication around every primal edge dual cycle
        perms = [d3_perm(s_vals[eid], x_vec[eid]) for eid in range(E)]
        for e, (cyc_tets, cyc_eids) in edge_dual_cycles.items():
            prod = ID
            m = len(cyc_tets)
            for idx in range(m):
                t_from = cyc_tets[idx]
                t_to = cyc_tets[(idx + 1) % m]
                eid = cyc_eids[idx]
                u, v = dual_edges[eid][0], dual_edges[eid][1]
                g = perms[eid] if (t_from == u and t_to == v) else perm_inv(perms[eid])
                prod = perm_mul(g, prod)
            if e in L_edges:
                require(prod != ID and perm_mul(prod, prod) == ID,
                        f"Direct S_3 check: meridian {e} not reflection for basis {j}")
            else:
                require(prod == ID, f"Direct S_3 check: non-L edge {e} != ID for basis {j}")
        basis_x.append(x_vec)

    for i in range(k):
        pe = piv_edges[i]
        require(0 <= pe < E, f"Bad pivot edge {pe}")
        for j in range(k):
            require(basis_x[j][pe] == (1 if i == j else 0), f"Pivot identity failed at ({i},{j})")

    # Independent Gaussian elimination over F_3 on non-T_ref edges from first principles
    non_tref = [eid for eid in range(E) if eid not in tref_eids]
    col_map = {eid: idx for idx, eid in enumerate(non_tref)}
    rows_f3 = []
    for e, (cyc_tets, cyc_eids) in sorted(edge_dual_cycles.items()):
        if e in L_edges:
            continue
        row = [0] * len(non_tref)
        m = len(cyc_tets)
        S_after = 1
        for idx in range(m - 1, -1, -1):
            t_from = cyc_tets[idx]
            t_to = cyc_tets[(idx + 1) % m]
            eid = cyc_eids[idx]
            u, v = dual_edges[eid][0], dual_edges[eid][1]
            sv = s_vals[eid]
            coeff = S_after if (t_from == u and t_to == v) else -sv * S_after
            if eid in col_map:
                row[col_map[eid]] = (row[col_map[eid]] + coeff) % 3
            S_after *= sv
        require(S_after == 1, "Non-L edge holonomy sign != +1")
        if any(row):
            rows_f3.append(row)
    rank_f3, indep_basis = gf3_rref_nullspace(rows_f3, len(non_tref))
    require(len(indep_basis) == k, f"Independent F_3 nullity {len(indep_basis)} != {k}")

    return {
        "name": d["name"],
        "data_sha256": sha256_file(path),
        "f_vector": f_vec,
        "euler_characteristic": 0,
        "orientable": True,
        "all_vertex_links_s2": True,
        "knot_L": L,
        "knot_link_distances": dists,
        "knot_distance_budget": sum(dists),
        "pachner_total_moves": len(d["pachner_moves"]),
        "pachner_move_counts": pachner_counts,
        "pachner_reduces_to_boundary_delta4": True,
        "f3_nullity": len(indep_basis),
        "f3_twisted_h1_dim": len(indep_basis) - 1,
        "f3_rank": rank_f3,
        "direct_s3_verified": True,
        "obstruction_certified": len(indep_basis) > sum(dists),
    }


def verify_solid_torus_json(path):
    d = load_json_strict(path)
    tets = [tuple(t) for t in d["tets"]]
    require(d["name"] == "solid_torus_12v_27t", f"Bad solid torus name: {d['name']!r}")
    require(len(tets) == 27 and d["num_verts"] == 12 and d["num_tets"] == 27, "Bad solid torus counts")
    require(d["core"] == [0, 1, 2], f"Bad solid torus core: {d['core']!r}")
    require(d["boundary_verts"] == list(range(3, 12)), f"Bad solid torus boundary_verts: {d['boundary_verts']!r}")
    for i, t in enumerate(tets):
        require(len(t) == 4 and 0 <= t[0] < t[1] < t[2] < t[3] < 12, f"Bad solid torus tet {i}")
        if i > 0:
            require(tets[i - 1] < t, "Solid torus tets not strictly sorted")
    tet_verts = {x for t in tets for x in t}
    require(tet_verts == set(range(12)), f"Solid torus vertex set != 0..11: {sorted(tet_verts)}")
    edges = set()
    tri_cnt = defaultdict(int)
    for t in tets:
        for e in combinations(t, 2):
            edges.add(e)
        for tr in combinations(t, 3):
            tri_cnt[tr] += 1
    bdy_tris = [tr for tr, c in tri_cnt.items() if c == 1]
    int_tris = [tr for tr, c in tri_cnt.items() if c == 2]
    require(all(c in (1, 2) for c in tri_cnt.values()), "Bad triangle multiplicity in solid torus")
    require(len(edges) == 48 and len(tri_cnt) == 63 and len(bdy_tris) == 18 and len(int_tris) == 45,
            "Solid torus f-vector mismatch")
    bdy_verts = set(range(3, 12))
    bdy_tri_verts = {x for tr in bdy_tris for x in tr}
    require(bdy_tri_verts == bdy_verts, f"Boundary triangle vertex set != 3..11: {sorted(bdy_tri_verts)}")
    bdy_edges = {e for tr in bdy_tris for e in combinations(tr, 2)}
    require(all(set(tr).issubset(bdy_verts) for tr in bdy_tris), "Boundary triangle touches core")
    require(all(e in bdy_edges for e in edges if set(e).issubset(bdy_verts)), "Interior edge in boundary verts")
    require(all(not set(tr).issubset(bdy_verts) for tr in int_tris), "Interior tri in boundary verts")
    require(all(not set(t).issubset(bdy_verts) for t in tets), "Tet in boundary verts")
    require((0, 1, 2) not in tri_cnt, "Core triangle is filled")
    adjs = [verify_vertex_link_s2(tets, v) for v in (0, 1, 2)]
    dists = [bfs_dist(adjs[0], 1, 2), bfs_dist(adjs[1], 0, 2), bfs_dist(adjs[2], 0, 1)]
    require(dists == [2, 2, 2], f"Core link distances {dists} != [2,2,2]")
    return {
        "name": d["name"],
        "data_sha256": sha256_file(path),
        "f_vector": [12, 48, 63, 27],
        "boundary_triangles": 18,
        "interior_triangles": 45,
        "boundary_is_full_subcomplex": True,
        "core_vertex_links_s2": True,
        "core_link_distances": dists,
    }


def verify_c4_join_c6_json(path):
    d = load_json_strict(path)
    tets = [tuple(t) for t in d["tets"]]
    json_dual = [tuple(de) for de in d["dual_edges"]]
    require(d["name"] == "c4_join_c6", f"Bad C_4*C_6 name: {d['name']!r}")
    require(d["num_verts"] == 10 and d["num_tets"] == 24 and d["num_edges"] == 48,
            "Bad C_4*C_6 header counts")
    require(len(tets) == 24 and len(json_dual) == 48, "Bad C_4*C_6 counts")
    for i, t in enumerate(tets):
        require(len(t) == 4 and 0 <= t[0] < t[1] < t[2] < t[3] < 10, f"Bad C_4*C_6 tet {i}")
        if i > 0:
            require(tets[i - 1] < t, "C_4*C_6 tets not strictly sorted")

    tri_to_tets = defaultdict(list)
    for tid, t in enumerate(tets):
        for tr in combinations(t, 3):
            tri_to_tets[tr].append(tid)
    require(len(tri_to_tets) == 48, "C_4*C_6 triangle count != 48")
    dual = []
    for tr in sorted(tri_to_tets.keys()):
        ts = tri_to_tets[tr]
        require(len(ts) == 2, f"C_4*C_6 triangle {tr} in {len(ts)} tets")
        u, v = min(ts), max(ts)
        dual.append((u, v, tr[0], tr[1], tr[2]))
    require(dual == json_dual, "C_4*C_6 dual_edges mismatch vs tetrahedra-derived dual graph")

    dual_adj = defaultdict(list)
    for u, v, a, b, c in dual:
        dual_adj[u].append((v, (a, b, c)))
        dual_adj[v].append((u, (a, b, c)))
    orient = [-1] * 24
    orient[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w, tr in dual_adj[u]:
            iu = [i for i in range(4) if tets[u][i] not in tr][0]
            iw = [i for i in range(4) if tets[w][i] not in tr][0]
            req = orient[u] ^ (1 if (iu + iw) % 2 == 0 else 0)
            if orient[w] == -1:
                orient[w] = req
                q.append(w)
            else:
                require(orient[w] == req, "C_4*C_6 non-orientable")
    require(all(x != -1 for x in orient), "C_4*C_6 dual graph disconnected")
    require(d["orient_bits"] == orient, "C_4*C_6 orient_bits mismatch")

    for v in range(10):
        verify_vertex_link_s2(tets, v)
    move_counts = verify_pachner_replay(tets, d["pachner_moves"])

    def check_spanning_tree(eids):
        require(len(eids) == 23 and len(set(eids)) == 23, "Tree must have 23 distinct edges")
        adj = defaultdict(list)
        for eid in eids:
            require(0 <= eid < 48, "Tree edge out of range")
            u, v = dual[eid][0], dual[eid][1]
            adj[u].append(v)
            adj[v].append(u)
        seen = {0}
        dq = deque([0])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
        require(len(seen) == 24, "Tree does not span all 24 tets")

    def greedy_closure_size(init_eids):
        glued = set(init_eids)
        while True:
            added = []
            for eid in range(48):
                if eid in glued:
                    continue
                u, v, a, b, c = dual[eid]
                ok = False
                for w in (a, b, c):
                    seen = {u}
                    dq = deque([u])
                    while dq and not ok:
                        cur = dq.popleft()
                        if cur == v:
                            ok = True
                            break
                        for e2 in glued:
                            x, y, a2, b2, c2 = dual[e2]
                            if w in (a2, b2, c2):
                                nxt = y if x == cur else (x if y == cur else None)
                                if nxt is not None and nxt not in seen:
                                    seen.add(nxt)
                                    dq.append(nxt)
                    if ok:
                        break
                if ok:
                    added.append(eid)
            if not added:
                break
            glued.update(added)
        return len(glued)

    bad_eids = d["bad_tree_edges"]
    good_eids = d["good_tree_edges"]
    check_spanning_tree(bad_eids)
    check_spanning_tree(good_eids)
    bad_cl = greedy_closure_size(bad_eids)
    good_cl = greedy_closure_size(good_eids)
    require(bad_cl == 23, f"Bad tree closure {bad_cl} != 23")
    require(good_cl == 48, f"Good tree closure {good_cl} != 48")

    # Validate good_completion_order is a genuine legal 2-LC completion sequence from good_tree_edges
    good_order = d["good_completion_order"]
    require(len(good_order) == 25 and len(set(good_order)) == 25,
            "good_completion_order must have 25 distinct edges")
    glued_seq = set(good_eids)
    for step_idx, eid in enumerate(good_order):
        require(isinstance(eid, int) and not isinstance(eid, bool) and 0 <= eid < 48,
                f"good_completion_order[{step_idx}] out of range")
        require(eid not in glued_seq, f"good_completion_order[{step_idx}] already glued")
        u, v, a, b, c = dual[eid]
        legal = False
        for w in (a, b, c):
            seen = {u}
            dq = deque([u])
            while dq and not legal:
                cur = dq.popleft()
                if cur == v:
                    legal = True
                    break
                for e2 in glued_seq:
                    x, y, a2, b2, c2 = dual[e2]
                    if w in (a2, b2, c2):
                        nxt = y if x == cur else (x if y == cur else None)
                        if nxt is not None and nxt not in seen:
                            seen.add(nxt)
                            dq.append(nxt)
            if legal:
                break
        require(legal, f"Illegal 2-LC step at good_completion_order[{step_idx}] (eid={eid})")
        glued_seq.add(eid)
    require(len(glued_seq) == 48, "good_completion_order did not complete all 48 edges")
    return {
        "name": d["name"],
        "data_sha256": sha256_file(path),
        "num_verts": 10,
        "num_tets": 24,
        "num_edges": 48,
        "dual_graph_derived_from_tets": True,
        "orientable": True,
        "all_vertex_links_s2": True,
        "pachner_total_moves": len(d["pachner_moves"]),
        "pachner_move_counts": move_counts,
        "pachner_reduces_to_boundary_delta4": True,
        "bad_tree_edges": 23,
        "bad_tree_greedy_closure": bad_cl,
        "good_tree_edges": 23,
        "good_tree_greedy_closure": good_cl,
    }


def verify_link_certs_against_tets(V, tets, link_certs):
    require(len(link_certs) == V, f"link_certs count {len(link_certs)} != {V}")
    total_f = 0
    for v, lc in enumerate(link_certs):
        require(lc["v"] == v, f"link_cert vertex mismatch: {lc['v']} != {v}")
        expected_tri_tets = []
        for tid, t in enumerate(tets):
            if v in t:
                tr = tuple(x for x in t if x != v)
                expected_tri_tets.append((tr, tid))
        expected_tri_tets.sort(key=lambda x: x[0])
        exp_list = [[tid, tr[0], tr[1], tr[2]] for tr, tid in expected_tri_tets]
        require(lc["tri_tets"] == exp_list, f"link_cert tri_tets mismatch at v={v}")
        total_f += len(exp_list)
        lverts = sorted({x for tr, _ in expected_tri_tets for x in tr})
        ring_verts = [r[0] for r in lc["rings"]]
        require(ring_verts == lverts, f"link_cert ring vertices mismatch at v={v}")
        bfs_verts = sorted(b[0] for b in lc["bfs_parents"])
        require(bfs_verts == lverts, f"link_cert bfs vertices mismatch at v={v}")
    require(total_f == 4 * len(tets), f"link_certs total triangles {total_f} != 4*T")


def run_lean_export(root_dir):
    import subprocess, tempfile
    verify_lean_sh = os.path.join(root_dir, "lean", "verify_lean.sh")
    require(os.path.isfile(verify_lean_sh), f"Missing {verify_lean_sh} for Lean-evaluated sync")
    with tempfile.TemporaryDirectory(prefix="non2lc_lean_sync_") as tmp:
        out_json = os.path.join(tmp, "lean_export.json")
        res = subprocess.run(
            ["bash", verify_lean_sh, "--export-only", out_json],
            capture_output=True, text=True
        )
        require(res.returncode == 0,
                f"Lean export failed (exit {res.returncode}): {(res.stdout + res.stderr)[-1200:]}")
        return load_json_strict(out_json)


def verify_lean_sync(root_dir, lean_export_path=None):
    """Real Lean-evaluated constant synchronization across ALL 4 Lean data modules (zero regex)."""
    data_dir = os.path.join(root_dir, "data")
    if lean_export_path:
        le = load_json_strict(lean_export_path)
    else:
        le = run_lean_export(root_dir)

    for key, json_name in [
        ("witness_s27_258", "witness_s27_258.json"),
        ("witness_s57_576", "witness_s57_576.json"),
    ]:
        d = load_json_strict(os.path.join(data_dir, json_name))
        lw = le[key]
        require(lw["name"] == d["name"], f"{key} name mismatch: {lw['name']!r} != {d['name']!r}")
        require(lw["num_verts"] == d["num_verts"], f"{key} num_verts mismatch")
        require(lw["num_tets"] == d["num_tets"], f"{key} num_tets mismatch")
        require(lw["num_edges"] == d["num_edges"], f"{key} num_edges mismatch")
        require(lw["B"] == len(d["marked"]), f"{key} B mismatch")
        require(lw["k"] == d["k"], f"{key} k mismatch")
        require(lw["tets"] == d["tets"], f"{key} tets mismatch")
        require(lw["tet_tree_vals"] == d["tets"], f"{key} tetTree mismatch")
        require(lw["dual_edges"] == d["dual_edges"], f"{key} dual_edges mismatch")
        require(lw["derived_dual_edges"] == d["dual_edges"], f"{key} derived dual_edges mismatch")
        require(lw["edge_tree_vals"] == d["dual_edges"], f"{key} edgeTree mismatch")
        require(lw["orient_bits"] == d["orient_bits"], f"{key} orientTree mismatch")
        require(lw["s_bits"] == d["s_bits"], f"{key} sTree mismatch")
        # Root parent sentinel convention: JSON stores [-1, -1] for the unused root entry;
        # Lean stores unsigned Nat pair (0, 0) in `trefParentTree` at index 0.
        require(d["tref_parent"][0] == [-1, -1], f"{key} JSON tref_parent[0] sentinel != [-1, -1]")
        require(lw["tref_parent"][0] == [0, 0], f"{key} Lean tref_parent[0] sentinel != [0, 0]")
        require(lw["tref_parent"][1:] == d["tref_parent"][1:], f"{key} trefParentTree mismatch")
        require(lw["tref_depth"] == d["tref_depth"], f"{key} trefDepthTree mismatch")
        require(lw["marked"] == d["marked"], f"{key} markedList mismatch")
        require(lw["q_corner"] == d["q_corner"], f"{key} qTree mismatch")
        require(lw["piv_edges"] == d["piv_edges"], f"{key} pivList mismatch")
        require(lw["basis_y_corners"] == d["basis_y_corners"], f"{key} yTrees mismatch")
        require(lw["pachner_moves"] == d["pachner_moves"], f"{key} pachnerMoves mismatch")
        verify_link_certs_against_tets(d["num_verts"], d["tets"], lw["link_certs"])

    dst = load_json_strict(os.path.join(data_dir, "solid_torus_12v_27t.json"))
    require(le["solid_torus_12v_27t"]["tets"] == dst["tets"], "SolidTorus.lean tets mismatch vs JSON")

    dc = load_json_strict(os.path.join(data_dir, "c4_join_c6.json"))
    lc = le["c4_join_c6"]
    require(lc["num_verts"] == 10 and lc["num_tets"] == 24, "TreeDependence counts mismatch")
    require(lc["tets"] == dc["tets"], "TreeDependence c4c6Tets mismatch")
    require(lc["dual_edges"] == dc["dual_edges"], "TreeDependence c4c6Edges mismatch")
    require(lc["orient_bits"] == dc["orient_bits"], "TreeDependence c4c6Orient mismatch")
    require(lc["pachner_moves"] == dc["pachner_moves"], "TreeDependence c4c6PachnerMoves mismatch")
    require(lc["bad_tree_edges"] == dc["bad_tree_edges"], "TreeDependence badTreeList mismatch")
    require(lc["good_tree_edges"] == dc["good_tree_edges"], "TreeDependence goodTreeList mismatch")
    require(lc["good_completion_order"] == dc["good_completion_order"], "TreeDependence goodScheduleC4C6 mismatch")
    for label, e_list, p_list, d_list in [
        ("bad_tree", lc["bad_tree_edges"], lc["bad_tree_parent"], lc["bad_tree_depth"]),
        ("good_tree", lc["good_tree_edges"], lc["good_tree_parent"], lc["good_tree_depth"]),
    ]:
        require(len(p_list) == 24 and len(d_list) == 24 and d_list[0] == 0, f"{label} parent/depth shape bad")
        e_set = set(e_list)
        used = set()
        for t in range(1, 24):
            par, eid = p_list[t]
            require(eid in e_set and 0 <= par < 24 and d_list[par] < d_list[t], f"{label} parent/depth invalid at {t}")
            u, v = lc["dual_edges"][eid][0], lc["dual_edges"][eid][1]
            require((u == par and v == t) or (u == t and v == par), f"{label} parent edge mismatch at {t}")
            used.add(eid)
        require(used == e_set, f"{label} parent table does not match edge list")
    return True


def main():
    parser = argparse.ArgumentParser(description="Independent pure-Python verifier for Non-2-LC 3-Sphere Certificates.")
    parser.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    parser.add_argument("--out", default=None, help="Optional output path for canonical JSON summary.")
    parser.add_argument("--lean-export", default=None, help="Path to Lean-evaluated constant JSON from ExportWitnessData.lean.")
    parser.add_argument("--skip-lean-sync", action="store_true", help="Skip Lean sync check (for isolated data tests).")
    args = parser.parse_args()

    root = os.path.abspath(args.root)
    data_dir = os.path.join(root, "data")

    s27_res = verify_witness_json(os.path.join(data_dir, "witness_s27_258.json"))
    s57_res = verify_witness_json(os.path.join(data_dir, "witness_s57_576.json"))
    st_res = verify_solid_torus_json(os.path.join(data_dir, "solid_torus_12v_27t.json"))
    c46_res = verify_c4_join_c6_json(os.path.join(data_dir, "c4_join_c6.json"))
    lean_sync_ok = False if args.skip_lean_sync else verify_lean_sync(root, args.lean_export)

    summary = {
        "schema_version": "1.0.0",
        "verifier": "python_stdlib_zero_float",
        "witness_s27_258": s27_res,
        "witness_s57_576": s57_res,
        "solid_torus_12v_27t": st_res,
        "c4_join_c6": c46_res,
        "lean_data_sync_verified": lean_sync_ok,
        "all_checks_passed": True,
    }
    text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
