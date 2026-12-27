// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Standalone zero-dependency, zero-float C++17 exact verifier for
// Non-2-LC Triangulated 3-Sphere Certificates.
// Compiled and tested under both `-O3 -Wall -Wextra -Werror` and
// `-O1 -fsanitize=address,undefined -fno-sanitize-recover=all`.

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

void require(bool cond, const std::string &msg) {
  if (!cond) {
    throw std::runtime_error(msg);
  }
}

// ============================================================================
// Embedded RFC 6234 SHA-256 (zero external libraries)
// ============================================================================
struct Sha256 {
  uint32_t h[8];
  uint64_t total_len;
  uint8_t buf[64];
  size_t buf_len;

  static inline uint32_t rotr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32 - n));
  }

  void init() {
    h[0] = 0x6a09e667U; h[1] = 0xbb67ae85U; h[2] = 0x3c6ef372U; h[3] = 0xa54ff53aU;
    h[4] = 0x510e527fU; h[5] = 0x9b05688cU; h[6] = 0x1f83d9abU; h[7] = 0x5be0cd19U;
    total_len = 0;
    buf_len = 0;
  }

  void compress(const uint8_t block[64]) {
    static const uint32_t K[64] = {
      0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
      0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
      0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
      0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
      0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
      0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
      0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
      0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
    };
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
      w[i] = (uint32_t(block[4 * i]) << 24) | (uint32_t(block[4 * i + 1]) << 16) |
             (uint32_t(block[4 * i + 2]) << 8) | uint32_t(block[4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
      uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
      uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; ++i) {
      uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t t1 = hh + S1 + ch + K[i] + w[i];
      uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t t2 = S0 + maj;
      hh = g; g = f; f = e; e = d + t1;
      d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
  }

  void update(const uint8_t *data, size_t len) {
    total_len += len;
    size_t i = 0;
    if (buf_len > 0) {
      while (buf_len < 64 && i < len) buf[buf_len++] = data[i++];
      if (buf_len == 64) { compress(buf); buf_len = 0; }
    }
    while (i + 64 <= len) { compress(data + i); i += 64; }
    while (i < len) buf[buf_len++] = data[i++];
  }

  std::string finish_hex() {
    uint64_t bit_len = total_len * 8ULL;
    uint8_t pad = 0x80;
    update(&pad, 1);
    uint8_t zero = 0x00;
    while (buf_len != 56) update(&zero, 1);
    uint8_t len_bytes[8];
    for (int i = 0; i < 8; ++i) len_bytes[i] = static_cast<uint8_t>((bit_len >> (56 - 8 * i)) & 0xffU);
    update(len_bytes, 8);
    std::ostringstream oss;
    oss << std::hex << std::setfill('0');
    for (int i = 0; i < 8; ++i) oss << std::setw(8) << h[i];
    return oss.str();
  }
};

std::string sha256_file(const std::string &path) {
  std::ifstream ifs(path, std::ios::binary);
  require(ifs.good(), "Cannot open file: " + path);
  Sha256 ctx;
  ctx.init();
  char buf[65536];
  while (ifs.good()) {
    ifs.read(buf, sizeof(buf));
    std::streamsize n = ifs.gcount();
    if (n > 0) ctx.update(reinterpret_cast<const uint8_t *>(buf), static_cast<size_t>(n));
  }
  return ctx.finish_hex();
}

// ============================================================================
// Strict Zero-Float Recursive-Descent JSON Parser
// ============================================================================
struct JsonVal {
  enum Kind { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } kind = J_NULL;
  bool bval = false;
  int64_t ival = 0;
  std::string sval;
  std::vector<JsonVal> arr;
  std::map<std::string, JsonVal> obj;

  const JsonVal &at(const std::string &k) const {
    require(kind == J_OBJ, "Expected JSON object");
    auto it = obj.find(k);
    require(it != obj.end(), "Missing JSON key: " + k);
    return it->second;
  }
  int64_t as_int() const { require(kind == J_INT, "Expected JSON integer"); return ival; }
  int as_int32() const {
    int64_t v = as_int();
    require(v >= static_cast<int64_t>(std::numeric_limits<int>::min()) &&
            v <= static_cast<int64_t>(std::numeric_limits<int>::max()),
            "JSON integer out of 32-bit int range");
    return static_cast<int>(v);
  }
  const std::string &as_str() const { require(kind == J_STR, "Expected JSON string"); return sval; }
  const std::vector<JsonVal> &as_arr() const { require(kind == J_ARR, "Expected JSON array"); return arr; }
};

struct JsonParser {
  const std::string &s;
  size_t pos = 0;

  void skip_ws() {
    while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) ++pos;
  }

  JsonVal parse_value() {
    skip_ws();
    require(pos < s.size(), "Unexpected EOF in JSON");
    char c = s[pos];
    if (c == '{') return parse_obj();
    if (c == '[') return parse_arr();
    if (c == '"') { JsonVal v; v.kind = JsonVal::J_STR; v.sval = parse_str(); return v; }
    if (c == 't') { require(s.compare(pos, 4, "true") == 0, "Bad true"); pos += 4; JsonVal v; v.kind = JsonVal::J_BOOL; v.bval = true; return v; }
    if (c == 'f') { require(s.compare(pos, 5, "false") == 0, "Bad false"); pos += 5; JsonVal v; v.kind = JsonVal::J_BOOL; v.bval = false; return v; }
    if (c == 'n') { require(s.compare(pos, 4, "null") == 0, "Bad null"); pos += 4; return JsonVal(); }
    if (c == '-' || (c >= '0' && c <= '9')) return parse_int();
    throw std::runtime_error(std::string("Unexpected JSON char: ") + c);
  }

  std::string parse_str() {
    require(s[pos] == '"', "Expected '\"'");
    ++pos;
    std::string out;
    while (pos < s.size() && s[pos] != '"') {
      if (s[pos] == '\\') {
        ++pos;
        require(pos < s.size(), "Unterminated escape");
        char e = s[pos++];
        if (e == '"' || e == '\\' || e == '/') out.push_back(e);
        else if (e == 'n') out.push_back('\n');
        else if (e == 'r') out.push_back('\r');
        else if (e == 't') out.push_back('\t');
        else throw std::runtime_error("Unsupported escape in JSON");
      } else {
        out.push_back(s[pos++]);
      }
    }
    require(pos < s.size() && s[pos] == '"', "Unterminated string");
    ++pos;
    return out;
  }

  JsonVal parse_int() {
    size_t start = pos;
    if (s[pos] == '-') ++pos;
    require(pos < s.size() && s[pos] >= '0' && s[pos] <= '9', "Bad integer");
    while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') ++pos;
    require(pos == s.size() || (s[pos] != '.' && s[pos] != 'e' && s[pos] != 'E'),
            "Floating-point literal rejected in zero-float verifier");
    JsonVal v;
    v.kind = JsonVal::J_INT;
    v.ival = std::stoll(s.substr(start, pos - start));
    return v;
  }

  JsonVal parse_arr() {
    ++pos; // '['
    JsonVal v;
    v.kind = JsonVal::J_ARR;
    skip_ws();
    if (pos < s.size() && s[pos] == ']') { ++pos; return v; }
    while (true) {
      v.arr.push_back(parse_value());
      skip_ws();
      require(pos < s.size(), "Unterminated array");
      if (s[pos] == ']') { ++pos; break; }
      require(s[pos] == ',', "Expected ',' in array");
      ++pos;
    }
    return v;
  }

  JsonVal parse_obj() {
    ++pos; // '{'
    JsonVal v;
    v.kind = JsonVal::J_OBJ;
    skip_ws();
    if (pos < s.size() && s[pos] == '}') { ++pos; return v; }
    while (true) {
      skip_ws();
      std::string k = parse_str();
      skip_ws();
      require(pos < s.size() && s[pos] == ':', "Expected ':' in object");
      ++pos;
      require(v.obj.find(k) == v.obj.end(), "Duplicate JSON key: " + k);
      v.obj[k] = parse_value();
      skip_ws();
      require(pos < s.size(), "Unterminated object");
      if (s[pos] == '}') { ++pos; break; }
      require(s[pos] == ',', "Expected ',' in object");
      ++pos;
    }
    return v;
  }
};

JsonVal load_json(const std::string &path) {
  std::ifstream ifs(path);
  require(ifs.good(), "Cannot open JSON file: " + path);
  std::ostringstream oss;
  oss << ifs.rdbuf();
  std::string content = oss.str();
  JsonParser p{content, 0};
  JsonVal root = p.parse_value();
  p.skip_ws();
  require(p.pos == content.size(), "Trailing bytes after JSON document");
  return root;
}

// ============================================================================
// Exact Simplicial, Link S^2, Pachner, F_3, and S_3 Verification
// ============================================================================
using Tet = std::array<int, 4>;
using Tri = std::array<int, 3>;
using Edge = std::array<int, 2>;
using DualEdge = std::array<int, 5>; // u, v, a, b, c

Tet sort4(int a, int b, int c, int d) {
  Tet t = {a, b, c, d};
  std::sort(t.begin(), t.end());
  return t;
}

bool tet_has_vert(const Tet &t, int x) {
  return t[0] == x || t[1] == x || t[2] == x || t[3] == x;
}

bool tet_has_edge(const Tet &t, int u, int v) {
  return tet_has_vert(t, u) && tet_has_vert(t, v);
}

bool tet_has_tri(const Tet &t, const Tri &tr) {
  return tet_has_vert(t, tr[0]) && tet_has_vert(t, tr[1]) && tet_has_vert(t, tr[2]);
}

std::map<int, std::set<int>> verify_vertex_link_s2(const std::vector<Tet> &tets, int v) {
  std::vector<Tri> lk_tris;
  std::set<Tri> lk_tri_set;
  std::set<int> lk_verts;
  std::map<Edge, int> lk_edge_cnt;
  std::map<int, std::vector<Edge>> lk_v_opp;

  for (const auto &t : tets) {
    if (!tet_has_vert(t, v)) continue;
    Tri lt;
    int idx = 0;
    for (int x : t) if (x != v) lt[idx++] = x;
    require(idx == 3 && lk_tri_set.insert(lt).second, "Duplicate or invalid link triangle");
    lk_tris.push_back(lt);
    lk_verts.insert(lt[0]); lk_verts.insert(lt[1]); lk_verts.insert(lt[2]);
    lk_edge_cnt[{lt[0], lt[1]}]++;
    lk_edge_cnt[{lt[1], lt[2]}]++;
    lk_edge_cnt[{lt[0], lt[2]}]++;
    lk_v_opp[lt[0]].push_back({lt[1], lt[2]});
    lk_v_opp[lt[1]].push_back({lt[0], lt[2]});
    lk_v_opp[lt[2]].push_back({lt[0], lt[1]});
  }
  require(!lk_tris.empty(), "Empty vertex link");
  for (const auto &kv : lk_edge_cnt) {
    require(kv.second == 2, "Link edge does not lie in exact 2 link triangles");
  }
  for (int u : lk_verts) {
    std::map<int, std::vector<int>> adj_u;
    for (const auto &e : lk_v_opp[u]) {
      adj_u[e[0]].push_back(e[1]);
      adj_u[e[1]].push_back(e[0]);
    }
    require(adj_u.size() >= 3, "Vertex link cycle length < 3");
    for (const auto &kv : adj_u) require(kv.second.size() == 2, "Link of vertex in lk(v) not 2-regular");
    int start = adj_u.begin()->first;
    std::set<int> seen = {start};
    std::queue<int> q;
    q.push(start);
    while (!q.empty()) {
      int cur = q.front(); q.pop();
      for (int nxt : adj_u[cur]) if (seen.insert(nxt).second) q.push(nxt);
    }
    require(seen.size() == adj_u.size(), "Disconnected vertex link in lk(v)");
  }
  std::map<int, std::set<int>> adj;
  for (const auto &kv : lk_edge_cnt) {
    adj[kv.first[0]].insert(kv.first[1]);
    adj[kv.first[1]].insert(kv.first[0]);
  }
  int start = *lk_verts.begin();
  std::set<int> seen = {start};
  std::queue<int> q;
  q.push(start);
  while (!q.empty()) {
    int cur = q.front(); q.pop();
    for (int nxt : adj[cur]) if (seen.insert(nxt).second) q.push(nxt);
  }
  require(seen.size() == lk_verts.size(), "Vertex link 1-skeleton disconnected");
  int chi = static_cast<int>(lk_verts.size()) - static_cast<int>(lk_edge_cnt.size()) + static_cast<int>(lk_tris.size());
  require(chi == 2, "Vertex link Euler characteristic != 2");
  return adj;
}

int bfs_dist(const std::map<int, std::set<int>> &adj, int src, int dst) {
  if (src == dst) return 0;
  std::set<int> seen = {src};
  std::queue<std::pair<int, int>> q;
  q.push({src, 0});
  while (!q.empty()) {
    auto [u, d] = q.front(); q.pop();
    auto it = adj.find(u);
    if (it == adj.end()) continue;
    for (int w : it->second) {
      if (w == dst) return d + 1;
      if (seen.insert(w).second) q.push({w, d + 1});
    }
  }
  throw std::runtime_error("No BFS path in vertex link");
}

std::pair<int, int> gf3_rank_nullity(std::vector<std::vector<int>> mat, int ncols) {
  int m = static_cast<int>(mat.size());
  int rank = 0;
  for (int c = 0; c < ncols; ++c) {
    int piv = -1;
    for (int i = rank; i < m; ++i) {
      if (mat[i][c] != 0) { piv = i; break; }
    }
    if (piv == -1) continue;
    std::swap(mat[rank], mat[piv]);
    int inv = (mat[rank][c] == 1) ? 1 : 2;
    if (inv != 1) {
      for (int j = c; j < ncols; ++j) mat[rank][j] = (mat[rank][j] * inv) % 3;
    }
    for (int i = 0; i < m; ++i) {
      if (i != rank && mat[i][c] != 0) {
        int fac = mat[i][c];
        for (int j = c; j < ncols; ++j) {
          if (mat[rank][j]) {
            int val = (mat[i][j] - fac * mat[rank][j]) % 3;
            if (val < 0) val += 3;
            mat[i][j] = val;
          }
        }
      }
    }
    ++rank;
  }
  return {rank, ncols - rank};
}

struct WitnessSummary {
  std::string name;
  std::string data_sha256;
  std::array<int, 4> f_vector;
  int pachner_total;
  int c41, c32, c23;
  int f3_nullity, f3_rank;
};

WitnessSummary verify_witness(const std::string &path) {
  JsonVal d = load_json(path);
  std::string name = d.at("name").as_str();
  int V = d.at("num_verts").as_int32();
  int T = d.at("num_tets").as_int32();
  int E = d.at("num_edges").as_int32();
  int k = d.at("k").as_int32();

  const auto &tets_arr = d.at("tets").as_arr();
  require(V > 0 && T > 0 && k > 0 && static_cast<int>(tets_arr.size()) == T && E == 2 * T, "Bad tet/edge counts");
  std::vector<Tet> tets(T);
  for (int i = 0; i < T; ++i) {
    const auto &ta = tets_arr[i].as_arr();
    require(ta.size() == 4, "Tet must have 4 vertices");
    for (int j = 0; j < 4; ++j) tets[i][j] = ta[j].as_int32();
    require(tets[i][0] >= 0 && tets[i][0] < tets[i][1] && tets[i][1] < tets[i][2] &&
            tets[i][2] < tets[i][3] && tets[i][3] < V, "Invalid sorted tet");
    if (i > 0) require(tets[i - 1] < tets[i], "Tets not strictly sorted");
  }

  std::set<int> verts;
  std::set<Edge> edges;
  std::map<Tri, std::vector<int>> tri_to_tets;
  std::map<Edge, std::vector<int>> edge_to_tets;
  for (int tid = 0; tid < T; ++tid) {
    const Tet &t = tets[tid];
    for (int x : t) verts.insert(x);
    for (int i = 0; i < 4; ++i)
      for (int j = i + 1; j < 4; ++j) {
        Edge e = {t[i], t[j]};
        edges.insert(e);
        edge_to_tets[e].push_back(tid);
      }
    tri_to_tets[{t[0], t[1], t[2]}].push_back(tid);
    tri_to_tets[{t[0], t[1], t[3]}].push_back(tid);
    tri_to_tets[{t[0], t[2], t[3]}].push_back(tid);
    tri_to_tets[{t[1], t[2], t[3]}].push_back(tid);
  }
  require(static_cast<int>(verts.size()) == V && *verts.begin() == 0 && *verts.rbegin() == V - 1,
          "Vertex set != 0..V-1");
  require(static_cast<int>(tri_to_tets.size()) == E, "Triangle count != E");
  for (const auto &kv : tri_to_tets) require(kv.second.size() == 2, "Triangle not in exact 2 tets");
  std::array<int, 4> fvec = {V, static_cast<int>(edges.size()), E, T};
  const auto &fv_arr = d.at("f_vector").as_arr();
  require(fv_arr.size() == 4, "Bad f_vector length");
  for (int i = 0; i < 4; ++i) {
    require(fv_arr[i].as_int32() == fvec[i], "f_vector mismatch");
  }
  require(fvec[0] - fvec[1] + fvec[2] - fvec[3] == 0, "Euler characteristic != 0");

  // Dual edges
  const auto &de_arr = d.at("dual_edges").as_arr();
  require(static_cast<int>(de_arr.size()) == E, "dual_edges size != E");
  std::vector<DualEdge> dual_edges(E);
  int eid_chk = 0;
  for (const auto &kv : tri_to_tets) {
    const auto &da = de_arr[eid_chk].as_arr();
    require(da.size() == 5, "Bad dual edge entry");
    for (int j = 0; j < 5; ++j) dual_edges[eid_chk][j] = da[j].as_int32();
    Tri tr = {dual_edges[eid_chk][2], dual_edges[eid_chk][3], dual_edges[eid_chk][4]};
    require(tr == kv.first, "dual_edges triangle mismatch");
    int t1 = std::min(kv.second[0], kv.second[1]);
    int t2 = std::max(kv.second[0], kv.second[1]);
    require(dual_edges[eid_chk][0] == t1 && dual_edges[eid_chk][1] == t2, "dual_edges endpoint mismatch");
    ++eid_chk;
  }

  // Connected dual graph + orientability
  std::vector<std::vector<std::tuple<int, Tri, int>>> dual_adj(T);
  for (int eid = 0; eid < E; ++eid) {
    int u = dual_edges[eid][0], v = dual_edges[eid][1];
    Tri tr = {dual_edges[eid][2], dual_edges[eid][3], dual_edges[eid][4]};
    dual_adj[u].push_back({v, tr, eid});
    dual_adj[v].push_back({u, tr, eid});
  }
  std::vector<int> orient(T, -1);
  orient[0] = 0;
  std::queue<int> q;
  q.push(0);
  int visited = 1;
  while (!q.empty()) {
    int u = q.front(); q.pop();
    for (const auto &nb : dual_adj[u]) {
      int w = std::get<0>(nb);
      Tri tr = std::get<1>(nb);
      int iu = -1, iw = -1;
      for (int i = 0; i < 4; ++i) {
        if (tets[u][i] != tr[0] && tets[u][i] != tr[1] && tets[u][i] != tr[2]) iu = i;
        if (tets[w][i] != tr[0] && tets[w][i] != tr[1] && tets[w][i] != tr[2]) iw = i;
      }
      require(iu >= 0 && iw >= 0, "Bad opposite index");
      int req = orient[u] ^ (((iu + iw) % 2 == 0) ? 1 : 0);
      if (orient[w] == -1) { orient[w] = req; q.push(w); ++visited; }
      else require(orient[w] == req, "Complex is non-orientable");
    }
  }
  require(visited == T, "Dual graph disconnected");
  const auto &ob_arr = d.at("orient_bits").as_arr();
  require(static_cast<int>(ob_arr.size()) == T, "Bad orient_bits size");
  for (int t = 0; t < T; ++t) require(ob_arr[t].as_int() == orient[t], "orient_bits mismatch");

  // Vertex links S^2
  std::vector<std::map<int, std::set<int>>> link_adjs(V);
  for (int v = 0; v < V; ++v) link_adjs[v] = verify_vertex_link_s2(tets, v);

  // Knot L = [0,1,2] empty 3-cycle & distances (2,2,2)
  const auto &L_arr = d.at("knot_L").as_arr();
  require(L_arr.size() == 3 && L_arr[0].as_int() == 0 && L_arr[1].as_int() == 1 && L_arr[2].as_int() == 2,
          "Expected knot_L = [0,1,2]");
  std::set<Edge> L_edges = {{0, 1}, {1, 2}, {0, 2}};
  for (const auto &e : L_edges) require(edges.count(e) == 1, "Missing knot edge");
  require(tri_to_tets.count({0, 1, 2}) == 0, "Knot L is a filled triangle");
  require(bfs_dist(link_adjs[0], 1, 2) == 2, "dist(lk 0) != 2");
  require(bfs_dist(link_adjs[1], 0, 2) == 2, "dist(lk 1) != 2");
  require(bfs_dist(link_adjs[2], 0, 1) == 2, "dist(lk 2) != 2");

  // Pachner reduction replay
  std::set<Tet> active(tets.begin(), tets.end());
  const auto &moves_arr = d.at("pachner_moves").as_arr();
  int c41 = 0, c32 = 0, c23 = 0;
  for (const auto &mv : moves_arr) {
    std::string kind = mv.at("move").as_str();
    if (kind == "4-1") {
      ++c41;
      int v = mv.at("vertex").as_int32();
      const auto &nta = mv.at("new_tet").as_arr();
      require(nta.size() == 4, "Bad 4-1 new_tet");
      Tet nt = sort4(nta[0].as_int32(), nta[1].as_int32(),
                     nta[2].as_int32(), nta[3].as_int32());
      require(nt[0] < nt[1] && nt[1] < nt[2] && nt[2] < nt[3] && !tet_has_vert(nt, v), "Bad 4-1 verts");
      require(active.count(nt) == 0, "4-1 simplicial violation: new_tet exists");
      std::set<Tet> exp = {
        sort4(v, nt[1], nt[2], nt[3]), sort4(v, nt[0], nt[2], nt[3]),
        sort4(v, nt[0], nt[1], nt[3]), sort4(v, nt[0], nt[1], nt[2])
      };
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_vert(t, v)) star.insert(t);
      require(star == exp, "4-1 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(nt);
    } else if (kind == "3-2") {
      ++c32;
      const auto &ea = mv.at("edge").as_arr();
      const auto &ta = mv.at("new_tri").as_arr();
      require(ea.size() == 2 && ta.size() == 3, "Bad 3-2 args");
      int u = ea[0].as_int32(), v = ea[1].as_int32();
      if (u > v) std::swap(u, v);
      Tri nt = {ta[0].as_int32(), ta[1].as_int32(), ta[2].as_int32()};
      std::sort(nt.begin(), nt.end());
      require(u < v && nt[0] < nt[1] && nt[1] < nt[2], "Bad 3-2 sorted");
      require(u != nt[0] && u != nt[1] && u != nt[2] && v != nt[0] && v != nt[1] && v != nt[2], "Bad 3-2 disjoint");
      for (const auto &t : active) require(!tet_has_tri(t, nt), "3-2 simplicial violation: new_tri exists");
      std::set<Tet> exp = {
        sort4(u, v, nt[0], nt[1]), sort4(u, v, nt[1], nt[2]), sort4(u, v, nt[0], nt[2])
      };
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_edge(t, u, v)) star.insert(t);
      require(star == exp, "3-2 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(sort4(u, nt[0], nt[1], nt[2]));
      active.insert(sort4(v, nt[0], nt[1], nt[2]));
    } else if (kind == "2-3") {
      ++c23;
      const auto &ta = mv.at("tri").as_arr();
      const auto &ea = mv.at("new_edge").as_arr();
      require(ta.size() == 3 && ea.size() == 2, "Bad 2-3 args");
      Tri tr = {ta[0].as_int32(), ta[1].as_int32(), ta[2].as_int32()};
      std::sort(tr.begin(), tr.end());
      int u = ea[0].as_int32(), v = ea[1].as_int32();
      if (u > v) std::swap(u, v);
      require(u < v && tr[0] < tr[1] && tr[1] < tr[2], "Bad 2-3 sorted");
      require(u != tr[0] && u != tr[1] && u != tr[2] && v != tr[0] && v != tr[1] && v != tr[2], "Bad 2-3 disjoint");
      for (const auto &t : active) require(!tet_has_edge(t, u, v), "2-3 simplicial violation: new_edge exists");
      std::set<Tet> exp = {sort4(u, tr[0], tr[1], tr[2]), sort4(v, tr[0], tr[1], tr[2])};
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_tri(t, tr)) star.insert(t);
      require(star == exp, "2-3 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(sort4(u, v, tr[0], tr[1]));
      active.insert(sort4(u, v, tr[1], tr[2]));
      active.insert(sort4(u, v, tr[0], tr[2]));
    } else {
      throw std::runtime_error("Disallowed Pachner move kind: " + kind);
    }
  }
  require(active.size() == 5, "Final Pachner complex size != 5");
  std::set<int> fverts;
  for (const auto &t : active) for (int x : t) fverts.insert(x);
  require(fverts.size() == 5, "Final Pachner complex vertex count != 5");
  std::vector<int> fv(fverts.begin(), fverts.end());
  std::set<Tet> d4 = {
    {fv[1], fv[2], fv[3], fv[4]}, {fv[0], fv[2], fv[3], fv[4]},
    {fv[0], fv[1], fv[3], fv[4]}, {fv[0], fv[1], fv[2], fv[4]},
    {fv[0], fv[1], fv[2], fv[3]}
  };
  require(active == d4, "Final complex is NOT partial(Delta^4)");

  // Edge dual cycles
  std::map<Edge, std::pair<std::vector<int>, std::vector<int>>> edge_cycles;
  for (const auto &kv : edge_to_tets) {
    Edge e = kv.first;
    std::set<int> ts(kv.second.begin(), kv.second.end());
    std::map<int, std::vector<std::pair<int, int>>> cadj;
    for (int tid : ts) {
      for (const auto &nb : dual_adj[tid]) {
        int w = std::get<0>(nb);
        Tri tr = std::get<1>(nb);
        int eid = std::get<2>(nb);
        bool has0 = (tr[0] == e[0] || tr[1] == e[0] || tr[2] == e[0]);
        bool has1 = (tr[0] == e[1] || tr[1] == e[1] || tr[2] == e[1]);
        if (ts.count(w) && has0 && has1) cadj[tid].push_back({w, eid});
      }
    }
    for (const auto &ckv : cadj) require(ckv.second.size() == 2, "Non-cycle edge link");
    int start = *ts.begin();
    std::vector<int> cyc_tets = {start}, cyc_eids;
    int prev = -1, cur = start;
    while (true) {
      auto nbs = cadj[cur];
      auto chosen = (nbs[0].first != prev) ? nbs[0] : nbs[1];
      cyc_eids.push_back(chosen.second);
      if (chosen.first == start) break;
      cyc_tets.push_back(chosen.first);
      prev = cur; cur = chosen.first;
    }
    require(cyc_tets.size() == ts.size(), "Disconnected edge link");
    edge_cycles[e] = {cyc_tets, cyc_eids};
  }

  // Signs s_bits
  const auto &sb_arr = d.at("s_bits").as_arr();
  require(static_cast<int>(sb_arr.size()) == E, "Bad s_bits length");
  std::vector<int> s_bits(E), s_vals(E);
  for (int i = 0; i < E; ++i) {
    int b = sb_arr[i].as_int32();
    require(b == 0 || b == 1, "Bad s_bit");
    s_bits[i] = b; s_vals[i] = b ? -1 : 1;
  }
  for (const auto &kv : edge_cycles) {
    int parity = 0;
    for (int eid : kv.second.second) parity ^= s_bits[eid];
    require(parity == (L_edges.count(kv.first) ? 1 : 0), "Sign holonomy mismatch");
  }

  // T_ref
  const auto &tp_arr = d.at("tref_parent").as_arr();
  const auto &td_arr = d.at("tref_depth").as_arr();
  require(static_cast<int>(tp_arr.size()) == T && static_cast<int>(td_arr.size()) == T && td_arr[0].as_int() == 0,
          "Bad T_ref root");
  const auto &tp0 = tp_arr[0].as_arr();
  require(tp0.size() == 2 && tp0[0].as_int32() == -1 && tp0[1].as_int32() == -1,
          "Bad T_ref root parent sentinel (expected [-1, -1])");
  std::set<int> tref_eids;
  for (int t = 1; t < T; ++t) {
    const auto &tprow = tp_arr[t].as_arr();
    require(tprow.size() == 2, "Bad T_ref parent pair length");
    int p = tprow[0].as_int32();
    int eid = tprow[1].as_int32();
    require(p >= 0 && p < T && eid >= 0 && eid < E && td_arr[p].as_int() < td_arr[t].as_int(), "Bad T_ref step");
    int u = dual_edges[eid][0], v = dual_edges[eid][1];
    require((u == p && v == t) || (u == t && v == p), "Bad T_ref edge");
    tref_eids.insert(eid);
  }
  require(static_cast<int>(tref_eids.size()) == T - 1, "T_ref size != T - 1");

  // Marked & q_corner
  const auto &mk_arr = d.at("marked").as_arr();
  require(mk_arr.size() == 6 && k > 6, "Expected B=6 and k > 6");
  std::map<int, std::set<int>> marked_at;
  for (const auto &ma : mk_arr) {
    const auto &mrow = ma.as_arr();
    require(mrow.size() == 3, "Bad marked triple length");
    int mv = mrow[0].as_int32();
    int mT = mrow[1].as_int32();
    int me = mrow[2].as_int32();
    require(me >= 0 && me < E, "Marked edge OOB");
    const auto &de = dual_edges[me];
    require((mv == de[2] || mv == de[3] || mv == de[4]) && (mT == de[0] || mT == de[1]), "Bad marked triple");
    marked_at[mv].insert(me);
  }

  auto corner_idx = [&](int tid, int w) -> int {
    for (int ci = 0; ci < 4; ++ci) if (tets[tid][ci] == w) return 4 * tid + ci;
    throw std::runtime_error("Vertex not in tet");
  };

  const auto &qc_arr = d.at("q_corner").as_arr();
  require(static_cast<int>(qc_arr.size()) == 4 * T, "Bad q_corner length");
  std::vector<int> q_corner(4 * T);
  for (int i = 0; i < 4 * T; ++i) {
    q_corner[i] = qc_arr[i].as_int32();
    require(q_corner[i] == 0 || q_corner[i] == 1, "Bad q_corner bit");
  }
  for (int eid = 0; eid < E; ++eid) {
    int u = dual_edges[eid][0], v = dual_edges[eid][1];
    for (int idx = 2; idx < 5; ++idx) {
      int w = dual_edges[eid][idx];
      int wbit = marked_at[w].count(eid) ? 1 : 0;
      require(q_corner[corner_idx(v, w)] == (q_corner[corner_idx(u, w)] ^ s_bits[eid] ^ wbit),
              "q_corner equation failed");
    }
  }

  // Basis y_corners + pivot identity + direct S_3 permutation multiplication
  const auto &by_arr = d.at("basis_y_corners").as_arr();
  const auto &pv_arr = d.at("piv_edges").as_arr();
  require(static_cast<int>(by_arr.size()) == k && static_cast<int>(pv_arr.size()) == k, "Bad basis/pivot size");

  using Perm = std::array<int, 3>;
  auto d3_perm = [](int sv, int xv) -> Perm {
    Perm p;
    for (int z = 0; z < 3; ++z) { int r = (sv * z + xv) % 3; if (r < 0) r += 3; p[z] = r; }
    return p;
  };
  auto perm_mul = [](const Perm &p1, const Perm &p2) -> Perm { return {p1[p2[0]], p1[p2[1]], p1[p2[2]]}; };
  auto perm_inv = [](const Perm &p) -> Perm { Perm q; for (int i = 0; i < 3; ++i) q[p[i]] = i; return q; };
  const Perm ID = {0, 1, 2};

  std::vector<std::vector<int>> basis_x(k, std::vector<int>(E, 0));
  for (int j = 0; j < k; ++j) {
    const auto &yc_arr = by_arr[j].as_arr();
    require(static_cast<int>(yc_arr.size()) == 4 * T, "Bad y_corner length");
    std::vector<int> yc(4 * T);
    for (int i = 0; i < 4 * T; ++i) {
      yc[i] = yc_arr[i].as_int32();
      require(yc[i] >= 0 && yc[i] < 3, "Bad F3 value");
    }
    std::vector<Perm> perms(E);
    for (int eid = 0; eid < E; ++eid) {
      int u = dual_edges[eid][0], v = dual_edges[eid][1], sv = s_vals[eid];
      int vals[3];
      for (int idx = 0; idx < 3; ++idx) {
        int w = dual_edges[eid][2 + idx];
        int r = (yc[corner_idx(v, w)] - sv * yc[corner_idx(u, w)]) % 3;
        if (r < 0) r += 3;
        vals[idx] = r;
      }
      require(vals[0] == vals[1] && vals[0] == vals[2], "Corner potential mismatch");
      basis_x[j][eid] = vals[0];
      perms[eid] = d3_perm(sv, vals[0]);
    }
    for (int eid : tref_eids) require(basis_x[j][eid] == 0, "Basis nonzero on T_ref");
    for (const auto &kv : edge_cycles) {
      const auto &ct = kv.second.first;
      const auto &ce = kv.second.second;
      Perm prod = ID;
      size_t m = ct.size();
      for (size_t idx = 0; idx < m; ++idx) {
        int tf = ct[idx], tt = ct[(idx + 1) % m], eid = ce[idx];
        Perm g = (tf == dual_edges[eid][0] && tt == dual_edges[eid][1]) ? perms[eid] : perm_inv(perms[eid]);
        prod = perm_mul(g, prod);
      }
      if (L_edges.count(kv.first)) {
        require(prod != ID && perm_mul(prod, prod) == ID, "Direct S_3: meridian not reflection");
      } else {
        require(prod == ID, "Direct S_3: non-L edge != ID");
      }
    }
  }
  for (int i = 0; i < k; ++i) {
    int pe = pv_arr[i].as_int32();
    require(pe >= 0 && pe < E, "Bad pivot edge");
    for (int j = 0; j < k; ++j) require(basis_x[j][pe] == (i == j ? 1 : 0), "Pivot identity mismatch");
  }

  // Independent F_3 Gaussian elimination
  std::vector<int> non_tref;
  std::map<int, int> col_map;
  for (int eid = 0; eid < E; ++eid) {
    if (!tref_eids.count(eid)) {
      col_map[eid] = static_cast<int>(non_tref.size());
      non_tref.push_back(eid);
    }
  }
  int nfree = static_cast<int>(non_tref.size());
  std::vector<std::vector<int>> rows_f3;
  for (const auto &kv : edge_cycles) {
    if (L_edges.count(kv.first)) continue;
    std::vector<int> row(nfree, 0);
    const auto &ct = kv.second.first;
    const auto &ce = kv.second.second;
    int m = static_cast<int>(ct.size());
    int S_after = 1;
    for (int idx = m - 1; idx >= 0; --idx) {
      int tf = ct[idx], tt = ct[(idx + 1) % m], eid = ce[idx], sv = s_vals[eid];
      int coeff = (tf == dual_edges[eid][0] && tt == dual_edges[eid][1]) ? S_after : (-sv * S_after);
      auto it = col_map.find(eid);
      if (it != col_map.end()) {
        int val = (row[it->second] + coeff) % 3;
        if (val < 0) val += 3;
        row[it->second] = val;
      }
      S_after *= sv;
    }
    require(S_after == 1, "Non-L holonomy != +1");
    bool nz = false;
    for (int x : row) if (x != 0) { nz = true; break; }
    if (nz) rows_f3.push_back(std::move(row));
  }
  auto [rank_f3, nullity_f3] = gf3_rank_nullity(rows_f3, nfree);
  require(nullity_f3 == k, "Independent F_3 nullity mismatch");

  return {name, sha256_file(path), fvec, static_cast<int>(moves_arr.size()), c41, c32, c23, nullity_f3, rank_f3};
}

std::string verify_solid_torus(const std::string &path) {
  JsonVal d = load_json(path);
  const auto &ta = d.at("tets").as_arr();
  require(d.at("name").as_str() == "solid_torus_12v_27t", "Bad solid torus name");
  require(ta.size() == 27 && d.at("num_verts").as_int32() == 12 && d.at("num_tets").as_int32() == 27,
          "Bad solid torus counts");
  const auto &core_arr = d.at("core").as_arr();
  require(core_arr.size() == 3 && core_arr[0].as_int32() == 0 && core_arr[1].as_int32() == 1 &&
          core_arr[2].as_int32() == 2, "Bad solid torus core");
  const auto &bv_arr = d.at("boundary_verts").as_arr();
  require(bv_arr.size() == 9, "Bad solid torus boundary_verts length");
  for (int i = 0; i < 9; ++i) {
    require(bv_arr[i].as_int32() == 3 + i, "Bad solid torus boundary_verts");
  }
  std::vector<Tet> tets(27);
  for (int i = 0; i < 27; ++i) {
    const auto &row = ta[i].as_arr();
    require(row.size() == 4, "Bad solid torus tet");
    for (int j = 0; j < 4; ++j) tets[i][j] = row[j].as_int32();
    require(tets[i][0] >= 0 && tets[i][0] < tets[i][1] && tets[i][1] < tets[i][2] &&
            tets[i][2] < tets[i][3] && tets[i][3] < 12, "Bad solid torus tet verts");
    if (i > 0) require(tets[i - 1] < tets[i], "Solid torus tets not sorted");
  }
  std::set<int> tet_verts;
  std::set<Edge> edges;
  std::map<Tri, int> tri_cnt;
  for (const auto &t : tets) {
    for (int x : t) tet_verts.insert(x);
    for (int i = 0; i < 4; ++i)
      for (int j = i + 1; j < 4; ++j) edges.insert({t[i], t[j]});
    tri_cnt[{t[0], t[1], t[2]}]++; tri_cnt[{t[0], t[1], t[3]}]++;
    tri_cnt[{t[0], t[2], t[3]}]++; tri_cnt[{t[1], t[2], t[3]}]++;
  }
  require(tet_verts.size() == 12 && *tet_verts.begin() == 0 && *tet_verts.rbegin() == 11,
          "Solid torus vertex set != 0..11");
  int bdy = 0, intr = 0;
  std::set<Edge> bdy_edges;
  std::set<int> bdy_tri_verts;
  for (const auto &kv : tri_cnt) {
    require(kv.second == 1 || kv.second == 2, "Bad tri multiplicity in solid torus");
    bool all_bdy = (kv.first[0] >= 3 && kv.first[1] >= 3 && kv.first[2] >= 3);
    if (kv.second == 1) {
      ++bdy;
      require(all_bdy, "Boundary tri touches core");
      bdy_tri_verts.insert(kv.first[0]);
      bdy_tri_verts.insert(kv.first[1]);
      bdy_tri_verts.insert(kv.first[2]);
      bdy_edges.insert({kv.first[0], kv.first[1]});
      bdy_edges.insert({kv.first[1], kv.first[2]});
      bdy_edges.insert({kv.first[0], kv.first[2]});
    } else {
      ++intr;
      require(!all_bdy, "Interior tri contained in boundary verts");
    }
  }
  require(bdy_tri_verts.size() == 9 && *bdy_tri_verts.begin() == 3 && *bdy_tri_verts.rbegin() == 11,
          "Solid torus boundary triangle vertex set != 3..11");
  require(edges.size() == 48 && tri_cnt.size() == 63 && bdy == 18 && intr == 45, "Solid torus f-vector mismatch");
  for (const auto &e : edges) {
    if (e[0] >= 3 && e[1] >= 3) require(bdy_edges.count(e) == 1, "Interior edge in boundary verts");
  }
  for (const auto &t : tets) require(t[0] < 3, "Tet contained in boundary verts");
  require(tri_cnt.count({0, 1, 2}) == 0, "Core triangle filled");
  auto a0 = verify_vertex_link_s2(tets, 0);
  auto a1 = verify_vertex_link_s2(tets, 1);
  auto a2 = verify_vertex_link_s2(tets, 2);
  require(bfs_dist(a0, 1, 2) == 2 && bfs_dist(a1, 0, 2) == 2 && bfs_dist(a2, 0, 1) == 2, "Core distances != (2,2,2)");
  return sha256_file(path);
}

struct C4C6Summary {
  std::string data_sha256;
  int pachner_total;
  int c41, c32, c23;
};

void replay_pachner_moves(const std::vector<Tet> &tets, const std::vector<JsonVal> &moves_arr,
                          int &c41, int &c32, int &c23) {
  std::set<Tet> active(tets.begin(), tets.end());
  c41 = 0; c32 = 0; c23 = 0;
  for (const auto &mv : moves_arr) {
    std::string kind = mv.at("move").as_str();
    if (kind == "4-1") {
      ++c41;
      int v = mv.at("vertex").as_int32();
      const auto &nta = mv.at("new_tet").as_arr();
      require(nta.size() == 4, "Bad 4-1 new_tet");
      Tet nt = sort4(nta[0].as_int32(), nta[1].as_int32(),
                     nta[2].as_int32(), nta[3].as_int32());
      require(nt[0] < nt[1] && nt[1] < nt[2] && nt[2] < nt[3] && !tet_has_vert(nt, v), "Bad 4-1 verts");
      require(active.count(nt) == 0, "4-1 simplicial violation: new_tet exists");
      std::set<Tet> exp = {
        sort4(v, nt[1], nt[2], nt[3]), sort4(v, nt[0], nt[2], nt[3]),
        sort4(v, nt[0], nt[1], nt[3]), sort4(v, nt[0], nt[1], nt[2])
      };
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_vert(t, v)) star.insert(t);
      require(star == exp, "4-1 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(nt);
    } else if (kind == "3-2") {
      ++c32;
      const auto &ea = mv.at("edge").as_arr();
      const auto &ta = mv.at("new_tri").as_arr();
      require(ea.size() == 2 && ta.size() == 3, "Bad 3-2 args");
      int u = ea[0].as_int32(), v = ea[1].as_int32();
      if (u > v) std::swap(u, v);
      Tri nt = {ta[0].as_int32(), ta[1].as_int32(), ta[2].as_int32()};
      std::sort(nt.begin(), nt.end());
      require(u < v && nt[0] < nt[1] && nt[1] < nt[2], "Bad 3-2 sorted");
      require(u != nt[0] && u != nt[1] && u != nt[2] && v != nt[0] && v != nt[1] && v != nt[2], "Bad 3-2 disjoint");
      for (const auto &t : active) require(!tet_has_tri(t, nt), "3-2 simplicial violation: new_tri exists");
      std::set<Tet> exp = {
        sort4(u, v, nt[0], nt[1]), sort4(u, v, nt[1], nt[2]), sort4(u, v, nt[0], nt[2])
      };
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_edge(t, u, v)) star.insert(t);
      require(star == exp, "3-2 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(sort4(u, nt[0], nt[1], nt[2]));
      active.insert(sort4(v, nt[0], nt[1], nt[2]));
    } else if (kind == "2-3") {
      ++c23;
      const auto &ta = mv.at("tri").as_arr();
      const auto &ea = mv.at("new_edge").as_arr();
      require(ta.size() == 3 && ea.size() == 2, "Bad 2-3 args");
      Tri tr = {ta[0].as_int32(), ta[1].as_int32(), ta[2].as_int32()};
      std::sort(tr.begin(), tr.end());
      int u = ea[0].as_int32(), v = ea[1].as_int32();
      if (u > v) std::swap(u, v);
      require(tr[0] < tr[1] && tr[1] < tr[2] && u < v, "Bad 2-3 sorted");
      require(u != tr[0] && u != tr[1] && u != tr[2] && v != tr[0] && v != tr[1] && v != tr[2], "Bad 2-3 disjoint");
      for (const auto &t : active) require(!tet_has_edge(t, u, v), "2-3 simplicial violation: new_edge exists");
      std::set<Tet> exp = {
        sort4(u, tr[0], tr[1], tr[2]), sort4(v, tr[0], tr[1], tr[2])
      };
      std::set<Tet> star;
      for (const auto &t : active) if (tet_has_tri(t, tr)) star.insert(t);
      require(star == exp, "2-3 bad star");
      for (const auto &t : exp) active.erase(t);
      active.insert(sort4(u, v, tr[0], tr[1]));
      active.insert(sort4(u, v, tr[1], tr[2]));
      active.insert(sort4(u, v, tr[0], tr[2]));
    } else {
      throw std::runtime_error("Disallowed Pachner move kind: " + kind);
    }
  }
  require(active.size() == 5, "Final Pachner complex size != 5");
  std::set<int> vs;
  for (const auto &t : active) for (int x : t) vs.insert(x);
  require(vs.size() == 5, "Final Pachner vertex count != 5");
  std::vector<int> fv(vs.begin(), vs.end());
  std::set<Tet> exp_d4 = {
    {fv[1], fv[2], fv[3], fv[4]}, {fv[0], fv[2], fv[3], fv[4]},
    {fv[0], fv[1], fv[3], fv[4]}, {fv[0], fv[1], fv[2], fv[4]},
    {fv[0], fv[1], fv[2], fv[3]}
  };
  require(active == exp_d4, "Final Pachner complex is not boundary of Delta^4");
}

C4C6Summary verify_c4_join_c6(const std::string &path) {
  JsonVal d = load_json(path);
  const auto &ta = d.at("tets").as_arr();
  const auto &da = d.at("dual_edges").as_arr();
  require(d.at("name").as_str() == "c4_join_c6", "Bad C_4*C_6 name");
  require(d.at("num_verts").as_int32() == 10 && d.at("num_tets").as_int32() == 24 &&
          d.at("num_edges").as_int32() == 48, "Bad C_4*C_6 header counts");
  require(ta.size() == 24 && da.size() == 48, "Bad C_4*C_6 counts");
  std::vector<Tet> tets(24);
  for (int i = 0; i < 24; ++i) {
    const auto &row = ta[i].as_arr();
    require(row.size() == 4, "Bad C_4*C_6 tet");
    for (int j = 0; j < 4; ++j) tets[i][j] = row[j].as_int32();
    require(tets[i][0] >= 0 && tets[i][0] < tets[i][1] && tets[i][1] < tets[i][2] &&
            tets[i][2] < tets[i][3] && tets[i][3] < 10, "Bad C_4*C_6 tet verts");
    if (i > 0) require(tets[i - 1] < tets[i], "C_4*C_6 tets not strictly sorted");
  }
  std::map<Tri, std::vector<int>> tri_to_tets;
  for (int tid = 0; tid < 24; ++tid) {
    const auto &t = tets[tid];
    tri_to_tets[{t[1], t[2], t[3]}].push_back(tid);
    tri_to_tets[{t[0], t[2], t[3]}].push_back(tid);
    tri_to_tets[{t[0], t[1], t[3]}].push_back(tid);
    tri_to_tets[{t[0], t[1], t[2]}].push_back(tid);
  }
  require(tri_to_tets.size() == 48, "C_4*C_6 triangle count != 48");
  std::vector<DualEdge> dual(48);
  int eid_chk = 0;
  for (const auto &kv : tri_to_tets) {
    require(kv.second.size() == 2, "C_4*C_6 triangle not in exactly 2 tets");
    int t1 = std::min(kv.second[0], kv.second[1]);
    int t2 = std::max(kv.second[0], kv.second[1]);
    DualEdge derived = {t1, t2, kv.first[0], kv.first[1], kv.first[2]};
    const auto &row = da[eid_chk].as_arr();
    require(row.size() == 5, "Bad C_4*C_6 dual_edge entry");
    DualEdge json_de;
    for (int j = 0; j < 5; ++j) json_de[j] = row[j].as_int32();
    require(json_de == derived, "C_4*C_6 dual_edges mismatch vs tetrahedra-derived dual graph");
    dual[eid_chk] = derived;
    ++eid_chk;
  }
  std::vector<std::vector<std::tuple<int, Tri>>> dual_adj(24);
  for (int eid = 0; eid < 48; ++eid) {
    Tri tr = {dual[eid][2], dual[eid][3], dual[eid][4]};
    dual_adj[dual[eid][0]].push_back({dual[eid][1], tr});
    dual_adj[dual[eid][1]].push_back({dual[eid][0], tr});
  }
  std::vector<int> orient(24, -1);
  orient[0] = 0;
  std::queue<int> oq; oq.push(0);
  int ovis = 1;
  while (!oq.empty()) {
    int u = oq.front(); oq.pop();
    for (const auto &nb : dual_adj[u]) {
      int w = std::get<0>(nb);
      Tri tr = std::get<1>(nb);
      int iu = -1, iw = -1;
      for (int i = 0; i < 4; ++i) {
        if (tets[u][i] != tr[0] && tets[u][i] != tr[1] && tets[u][i] != tr[2]) iu = i;
        if (tets[w][i] != tr[0] && tets[w][i] != tr[1] && tets[w][i] != tr[2]) iw = i;
      }
      require(iu >= 0 && iw >= 0, "C_4*C_6 bad opposite index");
      int req = orient[u] ^ (((iu + iw) % 2 == 0) ? 1 : 0);
      if (orient[w] == -1) { orient[w] = req; oq.push(w); ++ovis; }
      else require(orient[w] == req, "C_4*C_6 non-orientable");
    }
  }
  require(ovis == 24, "C_4*C_6 dual graph disconnected");
  const auto &ob = d.at("orient_bits").as_arr();
  require(ob.size() == 24, "Bad C_4*C_6 orient_bits size");
  for (int t = 0; t < 24; ++t) require(ob[t].as_int() == orient[t], "C_4*C_6 orient_bits mismatch");

  for (int v = 0; v < 10; ++v) verify_vertex_link_s2(tets, v);
  int c41 = 0, c32 = 0, c23 = 0;
  const auto &pm = d.at("pachner_moves").as_arr();
  replay_pachner_moves(tets, pm, c41, c32, c23);

  auto check_tree = [&](const std::vector<int> &eids) {
    require(eids.size() == 23, "Tree edge count != 23");
    std::set<int> uniq(eids.begin(), eids.end());
    require(uniq.size() == 23, "Duplicate tree edge");
    std::vector<std::vector<int>> adj(24);
    for (int eid : eids) {
      require(eid >= 0 && eid < 48, "Tree edge out of range");
      int u = dual[eid][0], v = dual[eid][1];
      adj[u].push_back(v); adj[v].push_back(u);
    }
    std::vector<bool> seen(24, false);
    seen[0] = true;
    std::queue<int> q; q.push(0);
    int cnt = 1;
    while (!q.empty()) {
      int u = q.front(); q.pop();
      for (int w : adj[u]) if (!seen[w]) { seen[w] = true; q.push(w); ++cnt; }
    }
    require(cnt == 24, "Tree does not span 24 tets");
  };

  auto greedy_closure = [&](const std::vector<int> &init) -> int {
    std::set<int> glued(init.begin(), init.end());
    while (true) {
      std::vector<int> added;
      for (int eid = 0; eid < 48; ++eid) {
        if (glued.count(eid)) continue;
        int u = dual[eid][0], v = dual[eid][1];
        bool ok = false;
        for (int idx = 2; idx < 5 && !ok; ++idx) {
          int w = dual[eid][idx];
          std::vector<bool> seen(24, false);
          seen[u] = true;
          std::queue<int> q; q.push(u);
          while (!q.empty() && !ok) {
            int cur = q.front(); q.pop();
            if (cur == v) { ok = true; break; }
            for (int e2 : glued) {
              if (dual[e2][2] == w || dual[e2][3] == w || dual[e2][4] == w) {
                int nxt = (dual[e2][0] == cur) ? dual[e2][1] : ((dual[e2][1] == cur) ? dual[e2][0] : -1);
                if (nxt >= 0 && !seen[nxt]) { seen[nxt] = true; q.push(nxt); }
              }
            }
          }
        }
        if (ok) added.push_back(eid);
      }
      if (added.empty()) break;
      for (int e : added) glued.insert(e);
    }
    return static_cast<int>(glued.size());
  };

  std::vector<int> bad_eids, good_eids;
  for (const auto &x : d.at("bad_tree_edges").as_arr()) bad_eids.push_back(x.as_int32());
  for (const auto &x : d.at("good_tree_edges").as_arr()) good_eids.push_back(x.as_int32());
  check_tree(bad_eids);
  check_tree(good_eids);
  require(greedy_closure(bad_eids) == 23, "Bad tree closure != 23");
  require(greedy_closure(good_eids) == 48, "Good tree closure != 48");

  // Validate good_completion_order is a genuine legal 2-LC completion sequence from good_tree_edges
  const auto &go_arr = d.at("good_completion_order").as_arr();
  require(go_arr.size() == 25, "good_completion_order length != 25");
  std::set<int> glued_seq(good_eids.begin(), good_eids.end());
  for (size_t step_idx = 0; step_idx < go_arr.size(); ++step_idx) {
    int eid = go_arr[step_idx].as_int32();
    require(eid >= 0 && eid < 48, "good_completion_order edge out of range");
    require(glued_seq.count(eid) == 0, "good_completion_order edge already glued");
    int u = dual[eid][0], v = dual[eid][1];
    bool legal = false;
    for (int idx = 2; idx < 5 && !legal; ++idx) {
      int w = dual[eid][idx];
      std::vector<bool> seen(24, false);
      seen[u] = true;
      std::queue<int> q;
      q.push(u);
      while (!q.empty() && !legal) {
        int cur = q.front(); q.pop();
        if (cur == v) { legal = true; break; }
        for (int e2 : glued_seq) {
          if (dual[e2][2] == w || dual[e2][3] == w || dual[e2][4] == w) {
            int nxt = (dual[e2][0] == cur) ? dual[e2][1] : ((dual[e2][1] == cur) ? dual[e2][0] : -1);
            if (nxt >= 0 && !seen[nxt]) { seen[nxt] = true; q.push(nxt); }
          }
        }
      }
    }
    require(legal, "Illegal 2-LC step in good_completion_order");
    glued_seq.insert(eid);
  }
  require(glued_seq.size() == 48, "good_completion_order did not complete all 48 edges");
  return {sha256_file(path), static_cast<int>(pm.size()), c41, c32, c23};
}

void write_witness_json(std::ostream &os, const std::string &key, const WitnessSummary &w, bool comma) {
  os << "  \"" << key << "\": {\n"
     << "    \"all_vertex_links_s2\": true,\n"
     << "    \"data_sha256\": \"" << w.data_sha256 << "\",\n"
     << "    \"direct_s3_verified\": true,\n"
     << "    \"euler_characteristic\": 0,\n"
     << "    \"f3_nullity\": " << w.f3_nullity << ",\n"
     << "    \"f3_rank\": " << w.f3_rank << ",\n"
     << "    \"f3_twisted_h1_dim\": " << (w.f3_nullity - 1) << ",\n"
     << "    \"f_vector\": [\n"
     << "      " << w.f_vector[0] << ",\n"
     << "      " << w.f_vector[1] << ",\n"
     << "      " << w.f_vector[2] << ",\n"
     << "      " << w.f_vector[3] << "\n"
     << "    ],\n"
     << "    \"knot_L\": [\n"
     << "      0,\n"
     << "      1,\n"
     << "      2\n"
     << "    ],\n"
     << "    \"knot_distance_budget\": 6,\n"
     << "    \"knot_link_distances\": [\n"
     << "      2,\n"
     << "      2,\n"
     << "      2\n"
     << "    ],\n"
     << "    \"name\": \"" << w.name << "\",\n"
     << "    \"obstruction_certified\": true,\n"
     << "    \"orientable\": true,\n"
     << "    \"pachner_move_counts\": {\n"
     << "      \"2-3\": " << w.c23 << ",\n"
     << "      \"3-2\": " << w.c32 << ",\n"
     << "      \"4-1\": " << w.c41 << "\n"
     << "    },\n"
     << "    \"pachner_reduces_to_boundary_delta4\": true,\n"
     << "    \"pachner_total_moves\": " << w.pachner_total << "\n"
     << "  }" << (comma ? "," : "") << "\n";
}

} // namespace

int main(int argc, char **argv) {
  try {
    std::string root = ".";
    std::string out_path;
    for (int i = 1; i < argc; ++i) {
      std::string a = argv[i];
      if (a == "--root" && i + 1 < argc) root = argv[++i];
      else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
      else throw std::runtime_error("Unknown argument: " + a);
    }
    WitnessSummary s27 = verify_witness(root + "/data/witness_s27_258.json");
    WitnessSummary s57 = verify_witness(root + "/data/witness_s57_576.json");
    std::string st_sha = verify_solid_torus(root + "/data/solid_torus_12v_27t.json");
    C4C6Summary c46 = verify_c4_join_c6(root + "/data/c4_join_c6.json");

    std::ostringstream oss;
    oss << "{\n"
        << "  \"all_checks_passed\": true,\n"
        << "  \"c4_join_c6\": {\n"
        << "    \"all_vertex_links_s2\": true,\n"
        << "    \"bad_tree_edges\": 23,\n"
        << "    \"bad_tree_greedy_closure\": 23,\n"
        << "    \"data_sha256\": \"" << c46.data_sha256 << "\",\n"
        << "    \"dual_graph_derived_from_tets\": true,\n"
        << "    \"good_tree_edges\": 23,\n"
        << "    \"good_tree_greedy_closure\": 48,\n"
        << "    \"name\": \"c4_join_c6\",\n"
        << "    \"num_edges\": 48,\n"
        << "    \"num_tets\": 24,\n"
        << "    \"num_verts\": 10,\n"
        << "    \"orientable\": true,\n"
        << "    \"pachner_move_counts\": {\n"
        << "      \"2-3\": " << c46.c23 << ",\n"
        << "      \"3-2\": " << c46.c32 << ",\n"
        << "      \"4-1\": " << c46.c41 << "\n"
        << "    },\n"
        << "    \"pachner_reduces_to_boundary_delta4\": true,\n"
        << "    \"pachner_total_moves\": " << c46.pachner_total << "\n"
        << "  },\n"
        << "  \"schema_version\": \"1.0.0\",\n"
        << "  \"solid_torus_12v_27t\": {\n"
        << "    \"boundary_is_full_subcomplex\": true,\n"
        << "    \"boundary_triangles\": 18,\n"
        << "    \"core_link_distances\": [\n"
        << "      2,\n"
        << "      2,\n"
        << "      2\n"
        << "    ],\n"
        << "    \"core_vertex_links_s2\": true,\n"
        << "    \"data_sha256\": \"" << st_sha << "\",\n"
        << "    \"f_vector\": [\n"
        << "      12,\n"
        << "      48,\n"
        << "      63,\n"
        << "      27\n"
        << "    ],\n"
        << "    \"interior_triangles\": 45,\n"
        << "    \"name\": \"solid_torus_12v_27t\"\n"
        << "  },\n"
        << "  \"verifier\": \"cpp17_zero_float\",\n";
    write_witness_json(oss, "witness_s27_258", s27, true);
    write_witness_json(oss, "witness_s57_576", s57, false);
    oss << "}\n";

    if (!out_path.empty()) {
      std::ofstream ofs(out_path, std::ios::binary);
      require(ofs.good(), "Cannot write output: " + out_path);
      ofs << oss.str();
    } else {
      std::cout << oss.str();
    }
    return 0;
  } catch (const std::exception &ex) {
    std::cerr << "VERIFICATION_ERROR: " << ex.what() << "\n";
    return 1;
  }
}
