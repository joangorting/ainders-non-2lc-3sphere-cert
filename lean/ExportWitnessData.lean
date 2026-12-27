/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Non2LC3SphereCert

open Non2LC3SphereCert

namespace ExportWitnessData

def joinComma (xs : List String) : String :=
  String.intercalate "," xs

def jsonArr (xs : List String) : String :=
  "[" ++ joinComma xs ++ "]"

def jsonNat (n : Nat) : String := toString n

def jsonSignBit : Sign → String
  | Sign.pos => "0"
  | Sign.neg => "1"

def jsonF3 : F3 → String
  | F3.z0 => "0"
  | F3.z1 => "1"
  | F3.z2 => "2"

def jsonTet (t : Tet) : String :=
  jsonArr [jsonNat t.v0, jsonNat t.v1, jsonNat t.v2, jsonNat t.v3]

def jsonDualEdge (e : DualEdge) : String :=
  jsonArr [jsonNat e.u, jsonNat e.v, jsonNat e.a, jsonNat e.b, jsonNat e.c]

def jsonDualEdgeOpt : Option DualEdge → String
  | none => "null"
  | some e => jsonDualEdge e

def jsonPachnerMove : PachnerMove → String
  | PachnerMove.m41 v a b c d =>
    "{\"move\":\"4-1\",\"vertex\":" ++ jsonNat v ++ ",\"new_tet\":" ++
    jsonArr [jsonNat a, jsonNat b, jsonNat c, jsonNat d] ++ "}"
  | PachnerMove.m32 u v a b c =>
    "{\"move\":\"3-2\",\"edge\":" ++ jsonArr [jsonNat u, jsonNat v] ++
    ",\"new_tri\":" ++ jsonArr [jsonNat a, jsonNat b, jsonNat c] ++ "}"
  | PachnerMove.m23 a b c u v =>
    "{\"move\":\"2-3\",\"tri\":" ++ jsonArr [jsonNat a, jsonNat b, jsonNat c] ++
    ",\"new_edge\":" ++ jsonArr [jsonNat u, jsonNat v] ++ "}"

def jsonLinkCert (c : VertexLinkS2Cert) : String :=
  let tt := jsonArr (c.triTets.map (fun (tid, a, b, cc) =>
    jsonArr [jsonNat tid, jsonNat a, jsonNat b, jsonNat cc]))
  let rg := jsonArr (c.rings.map (fun (u, ring) =>
    jsonArr [jsonNat u, jsonArr (ring.map jsonNat)]))
  let bf := jsonArr (c.bfsParents.map (fun (u, p, d) =>
    jsonArr [jsonNat u, jsonNat p, jsonNat d]))
  "{\"v\":" ++ jsonNat c.v ++ ",\"tri_tets\":" ++ tt ++
  ",\"rings\":" ++ rg ++ ",\"bfs_parents\":" ++ bf ++ "}"

def exportWitness (name : String) (tets : List Tet) (orientTree : BTree Sign)
    (cert : FastF3CertData) (linkCerts : List VertexLinkS2Cert)
    (moves : List PachnerMove) : String :=
  let T := cert.numTets
  let E := cert.edges.length
  let tetTreeVals := (List.range T).map (fun i =>
    jsonTet (BTree.get ⟨0, 0, 0, 0⟩ cert.tetDepth cert.tetTree i))
  let edgeTreeVals := (List.range E).map (fun i =>
    jsonDualEdgeOpt (BTree.get none cert.edgeDepth cert.edgeTree i))
  let orientBits := (List.range T).map (fun i =>
    jsonSignBit (BTree.get Sign.pos cert.tetDepth orientTree i))
  let sBits := (List.range E).map (fun i =>
    jsonSignBit (BTree.get Sign.pos cert.edgeDepth cert.sTree i))
  let trefParent := (List.range T).map (fun i =>
    let p := BTree.get (0, 0) cert.tetDepth cert.trefParentTree i
    jsonArr [jsonNat p.1, jsonNat p.2])
  let trefDepth := (List.range T).map (fun i =>
    jsonNat (BTree.get 0 cert.tetDepth cert.trefDepthTree i))
  let marked := cert.markedList.map (fun (v, t, e) =>
    jsonArr [jsonNat v, jsonNat t, jsonNat e])
  let qCorner := ((List.range T).map (fun t =>
    let q := BTree.get ⟨Sign.pos, Sign.pos, Sign.pos, Sign.pos⟩ cert.tetDepth cert.qTree t
    [jsonSignBit q.c0, jsonSignBit q.c1, jsonSignBit q.c2, jsonSignBit q.c3])).flatten
  let yCorners := cert.yTrees.map (fun yt =>
    let flat := ((List.range T).map (fun t =>
      let q := BTree.get ⟨F3.z0, F3.z0, F3.z0, F3.z0⟩ cert.tetDepth yt t
      [jsonF3 q.c0, jsonF3 q.c1, jsonF3 q.c2, jsonF3 q.c3])).flatten
    jsonArr flat)
  let derivedEdges := dualEdgesOfTets tets
  "{" ++ joinComma [
    "\"name\":\"" ++ name ++ "\"",
    "\"num_verts\":" ++ jsonNat cert.numVerts,
    "\"num_tets\":" ++ jsonNat T,
    "\"num_edges\":" ++ jsonNat E,
    "\"B\":" ++ jsonNat cert.B,
    "\"k\":" ++ jsonNat cert.k,
    "\"tets\":" ++ jsonArr (tets.map jsonTet),
    "\"tet_tree_vals\":" ++ jsonArr tetTreeVals,
    "\"dual_edges\":" ++ jsonArr (cert.edges.map jsonDualEdge),
    "\"derived_dual_edges\":" ++ jsonArr (derivedEdges.map jsonDualEdge),
    "\"edge_tree_vals\":" ++ jsonArr edgeTreeVals,
    "\"orient_bits\":" ++ jsonArr orientBits,
    "\"s_bits\":" ++ jsonArr sBits,
    "\"tref_parent\":" ++ jsonArr trefParent,
    "\"tref_depth\":" ++ jsonArr trefDepth,
    "\"marked\":" ++ jsonArr marked,
    "\"q_corner\":" ++ jsonArr qCorner,
    "\"piv_edges\":" ++ jsonArr (cert.pivList.map jsonNat),
    "\"basis_y_corners\":" ++ jsonArr yCorners,
    "\"link_certs\":" ++ jsonArr (linkCerts.map jsonLinkCert),
    "\"pachner_moves\":" ++ jsonArr (moves.map jsonPachnerMove)
  ] ++ "}"

def exportC4C6 : String :=
  let schedOrder := goodScheduleC4C6.map (fun item => jsonNat item.1)
  "{" ++ joinComma [
    "\"num_verts\":" ++ jsonNat c4c6Complex.numVerts,
    "\"num_tets\":" ++ jsonNat c4c6Complex.numTets,
    "\"tets\":" ++ jsonArr (c4c6Tets.map jsonTet),
    "\"dual_edges\":" ++ jsonArr (c4c6Complex.edges.map jsonDualEdge),
    "\"orient_bits\":" ++ jsonArr (c4c6Orient.map jsonSignBit),
    "\"pachner_moves\":" ++ jsonArr (c4c6PachnerMoves.map jsonPachnerMove),
    "\"bad_tree_edges\":" ++ jsonArr (badTreeList.map jsonNat),
    "\"bad_tree_parent\":" ++ jsonArr (badTreeParList.map (fun p => jsonArr [jsonNat p.1, jsonNat p.2])),
    "\"bad_tree_depth\":" ++ jsonArr (badTreeDepList.map jsonNat),
    "\"good_tree_edges\":" ++ jsonArr (goodTreeList.map jsonNat),
    "\"good_tree_parent\":" ++ jsonArr (goodTreeParList.map (fun p => jsonArr [jsonNat p.1, jsonNat p.2])),
    "\"good_tree_depth\":" ++ jsonArr (goodTreeDepList.map jsonNat),
    "\"good_completion_order\":" ++ jsonArr schedOrder
  ] ++ "}"

def exportAll : String :=
  "{" ++ joinComma [
    "\"witness_s27_258\":" ++ exportWitness "S27_258" s27Tets s27OrientTree s27CertData s27LinkCerts s27PachnerMoves,
    "\"witness_s57_576\":" ++ exportWitness "S57_576" s57Tets s57OrientTree s57CertData s57LinkCerts s57PachnerMoves,
    "\"solid_torus_12v_27t\":{\"tets\":" ++ jsonArr (solidTorusTets.map jsonTet) ++ "}",
    "\"c4_join_c6\":" ++ exportC4C6
  ] ++ "}"

end ExportWitnessData

def main : IO Unit :=
  IO.println ExportWitnessData.exportAll
