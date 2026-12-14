#!/usr/bin/env python3
"""Emit pure-kernel Lean 4 certificate modules C6/CertData0.lean .. C6/CertData5.lean
from a 6-band JSON certificate file,
after verifying bit-exact agreement with C6/DirectedLog.lean and C6/BandVerify.lean."""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_JSON = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "data" / "cert_lean_39.json"
OUT_DIR = ROOT / "C6"

G_SCALE = 10**6
M_SCALE = 10**8
P_SCALE = 10**8
M2_SCALE = M_SCALE * M_SCALE
M8_SCALE = M2_SCALE ** 4
UNIT = 10**9
GU_MILLI = G_SCALE * UNIT // 1000
LOG2_LO = 693147072
LOG2_HI = 693147183


def reduced_log_lo(a: int, b: int) -> int:
    u, v = a - b, a + b
    p1 = UNIT * u // v
    p3 = p1 * u * u // (v * v)
    p5 = p3 * u * u // (v * v)
    p7 = p5 * u * u // (v * v)
    p9 = p7 * u * u // (v * v)
    p11 = p9 * u * u // (v * v)
    return 2 * (p1 // 1) + 2 * (p3 // 3) + 2 * (p5 // 5) + 2 * (p7 // 7) + 2 * (p9 // 9) + 2 * (p11 // 11)


LOG_TAB = [reduced_log_lo(128 + i, 128) for i in range(129)]
assert LOG_TAB[0] == 0 and LOG_TAB[128] == LOG2_LO


def quicklog_lo(a: int, b: int) -> int:
    """Bit-exact match of C6.quicklogLo."""
    assert a > 0 and b > 0
    k0 = (a.bit_length() - 1) - (b.bit_length() - 1)
    if k0 < 0:
        a1 = a * (1 << (-k0))
        b1 = b
    else:
        a1 = a
        b1 = b * (1 << k0)
    if a1 < b1:
        a2 = 2 * a1
        k = k0 - 1
    else:
        a2 = a1
        k = k0
    j = (a2 * 128) // b1
    v = j * b1
    t = ((a2 * 128 - v) * UNIT) // v
    t2 = (t * t + 2 * UNIT - 1) // (2 * UNIT)
    kterm = k * LOG2_LO if k >= 0 else k * LOG2_HI
    return LOG_TAB[j - 128] + kterm + t - t2


def hb_lo(x: int, n: int) -> int:
    if x == 0 or x == n:
        return 0
    return x * quicklog_lo(n, x) + (n - x) * quicklog_lo(n, n - x)


def hb_hi(x: int, n: int) -> int:
    if x == 0 or x == n:
        return 0
    return -x * quicklog_lo(x, n) - (n - x) * quicklog_lo(n - x, n)


def check_vpair(v1, v2, wit) -> bool:
    p, a, b, c = v1
    q, r, u, v = v2
    w0 = p * q
    w1 = a * r
    w2 = a * u
    w3 = b * r
    w4 = b * u
    w5 = c * (r + u + v) + (a + b) * v
    if wit is None:
        tail = w1 + w2 + w3 + w4 + w5
        return w0**4 + tail**4 <= M8_SCALE
    r0, r1, r2, r3, r4, r5 = wit
    n = r0 + r1 + r2 + r3 + r4 + r5
    sa, sb, sc, sd = r0 + r1, r0 + r2, r0 + r3, r0 + r4
    se, sf, sg, sh = n - sa, n - sb, n - sc, n - sd
    return (
        min(r0, r1, r2, r3, r4, r5) > 0
        and w0**4 * (sa * sb * sc * sd) <= M8_SCALE * r0**4
        and w1**4 * (sa * sf * sg * sh) <= M8_SCALE * r1**4
        and w2**4 * (se * sb * sg * sh) <= M8_SCALE * r2**4
        and w3**4 * (se * sf * sc * sh) <= M8_SCALE * r3**4
        and w4**4 * (se * sf * sg * sd) <= M8_SCALE * r4**4
        and w5**4 * (se * sf * sg * sh) <= M8_SCALE * r5**4
    )


def fmt_match_table(name: str, ret_type: str, entries: list[str], default: str, base: int = 8) -> str:
    lines = [f"private def {name} (i : ℕ) : {ret_type} :=", f"  match i / {base}, i % {base} with"]
    row = []
    for idx, val in enumerate(entries):
        q, r = divmod(idx, base)
        row.append(f"| {q:2d}, {r} => {val}")
        if len(row) == 4:
            lines.append("  " + " ".join(row))
            row = []
    if row:
        lines.append("  " + " ".join(row))
    lines.append(f"  | _, _ => {default}")
    return "\n".join(lines)


def fmt_tree_proof(prefix: str, pred_expr: str, leaf_d: int, total_d: int) -> tuple[list[str], str]:
    """Emit leaf `by decide` lemmas at depth `leaf_d` and combine with `checkRange_succ` up to `total_d`."""
    lines = []
    step = 1 << leaf_d
    n_leaves = 1 << (total_d - leaf_d)
    cur_names = []
    for idx in range(n_leaves):
        lo = idx * step
        nm = f"{prefix}_L{idx}"
        lines.append(f"private lemma {nm} : checkRange ({pred_expr}) {leaf_d} {lo} = true := by decide")
        cur_names.append((nm, lo))

    def build(d: int, items: list[tuple[str, int]]) -> str:
        if len(items) == 1:
            return items[0][0]
        mid = len(items) // 2
        left = build(d - 1, items[:mid])
        right = build(d - 1, items[mid:])
        return f"checkRange_succ ({left}) ({right})"

    return lines, build(total_d, cur_names)


def emit_band(b_idx: int, band: dict) -> None:
    lo_num = band["L"]
    hi_num = band["U"]
    nodes = band["nodes"]
    t_mids = band["t_mids"]
    price_a, price_f, price_g = band["prices"]
    verts = band["verts"]
    mixes_flat = band["mixes"]
    witnesses_flat = band["witnesses"]

    K = len(nodes)
    V = len(verts)
    assert nodes[0] == 0 and nodes[-1] == G_SCALE
    assert len(t_mids) == K - 1
    assert len(mixes_flat) == K * (K + 1) // 2
    assert len(witnesses_flat) == V * (V + 1) // 2

    e_lo = [hb_lo(x, G_SCALE) for x in nodes]
    e_hi = [hb_hi(x, G_SCALE) for x in nodes]
    err = [0] * K
    for j in range(K - 1):
        x, y, t = nodes[j], nodes[j + 1], t_mids[j]
        assert x < y and 0 < t < M_SCALE
        tx = -x * quicklog_lo(t, M_SCALE) - (G_SCALE - x) * quicklog_lo(M_SCALE - t, M_SCALE)
        ty = -y * quicklog_lo(t, M_SCALE) - (G_SCALE - y) * quicklog_lo(M_SCALE - t, M_SCALE)
        err[j] = max(err[j], tx - e_lo[j])
        err[j + 1] = max(err[j + 1], ty - e_lo[j + 1])

    # Verify all node/interval/vert/vpair/npair checks bit-for-bit in Python!
    for k in range(K):
        assert 0 <= nodes[k] <= G_SCALE and err[k] >= 0
    for v in verts:
        assert all(c > 0 for c in v)

    # Unpack witnesses[j][k] for k <= j
    wit_rows = [[] for _ in range(V)]
    pos = 0
    for j in range(V):
        for k in range(j + 1):
            w = witnesses_flat[pos]
            pos += 1
            assert check_vpair(verts[j], verts[k], w), f"VPair fail band {b_idx} ({j},{k})"
            wit_rows[j].append(w)

    # Unpack mixes[i][j] for i <= j
    mix_rows = [{} for _ in range(K)]
    pos = 0
    both = verts + [[p, b, a, c] for p, a, b, c in verts]
    def scaled_cost(i, j):
        return (
            price_a[i] * (2 * G_SCALE * UNIT) * (nodes[j] - 610000)
            + price_f[i] * (2 * G_SCALE) * (e_hi[j] + err[j] - lo_num * GU_MILLI)
            + price_g[i] * (2 * G_SCALE) * (hi_num * GU_MILLI - e_lo[j])
        )
    min_slack = None
    for i in range(K):
        for j in range(i, K):
            mx = mixes_flat[pos]
            pos += 1
            mix_rows[i][j] = mx
            assert sum(w for _, w in mx) == M_SCALE
            assert all(0 <= idx < 2 * V and w > 0 for idx, w in mx)
            tvec = [sum(both[idx][s] * w for idx, w in mx) for s in range(4)]
            assert all(t > 0 for t in tvec)
            x, y = nodes[i], nodes[j]
            counts = (x * y, x * (G_SCALE - y), (G_SCALE - x) * y, (G_SCALE - x) * (G_SCALE - y))
            logs_int = sum(cnt * quicklog_lo(val, M2_SCALE) for cnt, val in zip(counts, tvec) if cnt)
            hxy_int = hb_lo(x * y, G_SCALE * G_SCALE)
            lhs = (
                4 * P_SCALE * logs_int
                + G_SCALE * P_SCALE * (e_lo[i] + e_lo[j])
                + 2 * P_SCALE * hxy_int
                - 3 * G_SCALE * P_SCALE * (err[i] + err[j])
                - scaled_cost(i, j)
                - scaled_cost(j, i)
            )
            rhs = hi_num * G_SCALE * UNIT * P_SCALE
            assert lhs >= rhs, f"NPair fail band {b_idx} ({i},{j}): lhs={lhs} < rhs={rhs}"
            slack = (lhs - rhs) / (2 * G_SCALE**2 * UNIT * P_SCALE)
            min_slack = slack if min_slack is None else min(min_slack, slack)

    print(f"[PY-OK] Band {b_idx} [{lo_num},{hi_num}]: K={K}, V={V}, vpairs={V*(V+1)//2}, npairs={K*(K+1)//2}, min_slack={min_slack:.6e}")

    # Depth calculations
    dK = max(1, (K - 1).bit_length())  # 2^dK >= K
    dV = max(1, (V - 1).bit_length())  # 2^dV >= V

    out = []
    out.append(f"""/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6.BandVerify

/-!
# Band {b_idx} Certificate (`[{lo_num}/1000, {hi_num}/1000]`)

Auto-generated from `cert_lean_39.json` (`K = {K}` grid nodes, `V = {V}` base vertices,
`{V*(V+1)//2}` unordered vertex pairs, `{K*(K+1)//2}` upper-triangular node pairs).
Verified purely by Lean's kernel via `decide`.
-/

@[expose] public section

namespace C6.Band{b_idx}
""")

    out.append(fmt_match_table("node", "ℕ", [str(x) for x in nodes], "0"))
    out.append("")
    out.append(fmt_match_table("tmid", "ℕ", [str(x) for x in t_mids], "0"))
    out.append("")
    out.append(fmt_match_table("eLo", "ℤ", [str(x) for x in e_lo], "0"))
    out.append("")
    out.append(fmt_match_table("eHi", "ℤ", [str(x) for x in e_hi], "0"))
    out.append("")
    out.append(fmt_match_table("err", "ℤ", [str(x) for x in err], "0"))
    out.append("")
    out.append(fmt_match_table("priceA", "ℕ", [str(x) for x in price_a], "0"))
    out.append("")
    out.append(fmt_match_table("priceF", "ℕ", [str(x) for x in price_f], "0"))
    out.append("")
    out.append(fmt_match_table("priceG", "ℕ", [str(x) for x in price_g], "0"))
    out.append("")
    out.append(fmt_match_table("vert", "Vec4", [f"({p}, {a}, {b}, {c})" for p, a, b, c in verts], "(1, 1, 1, 1)"))
    out.append("")

    # Mixture rows: mixRow_i (j : ℕ)
    for i in range(K):
        entries = []
        for j in range(K):
            if j < i:
                entries.append("[]")
            else:
                mx = mix_rows[i][j]
                entries.append("[" + ", ".join(f"({idx}, {w})" for idx, w in mx) + "]")
        out.append(fmt_match_table(f"mixRow_{i}", "List (ℕ × ℕ)", entries, "[]"))
    out.append("")
    out.append(
        "private def mix (i j : ℕ) : List (ℕ × ℕ) :=\n  match i / 8, i % 8 with\n"
        + "\n".join(
            "  " + " ".join(f"| {idx // 8:2d}, {idx % 8} => mixRow_{idx} j" for idx in range(r, min(r + 4, K)))
            for r in range(0, K, 4)
        )
        + "\n  | _, _ => []"
    )
    out.append("")

    # Witness rows: witRow_j (k : ℕ) for k <= j
    for j in range(V):
        entries = []
        for k in range(j + 1):
            w = wit_rows[j][k]
            if w is None:
                entries.append("none")
            else:
                entries.append(f"some ({w[0]}, {w[1]}, {w[2]}, {w[3]}, {w[4]}, {w[5]})")
        out.append(fmt_match_table(f"witRow_{j}", "Option Vec6", entries, "none"))
    out.append("")
    out.append(
        "private def wit (j k : ℕ) : Option Vec6 :=\n  match j / 8, j % 8 with\n"
        + "\n".join(
            "  " + " ".join(f"| {idx // 8:2d}, {idx % 8} => witRow_{idx} k" for idx in range(r, min(r + 4, V)))
            for r in range(0, V, 4)
        )
        + "\n  | _, _ => none"
    )
    out.append("")

    out.append(f"""private def data : BandData where
  loNum := {lo_num}
  hiNum := {hi_num}
  K := {K}
  V := {V}
  node := node
  tmid := tmid
  eLo := eLo
  eHi := eHi
  err := err
  priceA := priceA
  priceF := priceF
  priceG := priceG
  vert := vert
  mix := mix

private lemma checkRange_succ {{P : ℕ → Bool}} {{d lo : ℕ}}
    (h1 : checkRange P d lo = true) (h2 : checkRange P d (lo + 2 ^ d) = true) :
    checkRange P (d + 1) lo = true := by
  simp only [checkRange, Bool.and_eq_true]; exact ⟨h1, h2⟩

private lemma hnodes_chk : checkRange (fun k => decide ({K} ≤ k) || checkNode data k) {dK} 0 = true := by decide
private lemma hinter_chk : checkRange (fun j => decide ({K - 1} ≤ j) || checkInterval data j) {dK} 0 = true := by decide
private lemma hverts_chk : checkRange (fun v => decide ({V} ≤ v) || checkVertPos data v) {dV} 0 = true := by decide

private def checkVRow (j : ℕ) : Bool :=
  if {V} ≤ j then true
  else checkRange (fun k => decide (j < k) || checkVPair (vert j) (vert k) (wit j k)) {dV} 0

private def checkNRow (i : ℕ) : Bool :=
  if {K} ≤ i then true
  else checkRange (fun j => decide (j < i ∨ {K} ≤ j) || checkNodePair data i j) {dK} 0
""")

    # Vertex-pair checks: 4 rows per `by decide` leaf (leaf_d = 2, <= 488 checks/leaf)
    v_leaf_d = min(2, dV)
    v_lines, v_proof = fmt_tree_proof("hv", "checkVRow", v_leaf_d, dV)
    out.extend(v_lines)
    out.append(f"private lemma hvpairs_chk : checkRange checkVRow {dV} 0 = true :=\n  {v_proof}")
    out.append("")

    # Node-pair checks: 2 rows per `by decide` leaf (leaf_d = 1, <= 114 checks/leaf)
    n_leaf_d = min(1, dK)
    n_lines, n_proof = fmt_tree_proof("hn", "checkNRow", n_leaf_d, dK)
    out.extend(n_lines)
    out.append(f"private lemma hnpairs_chk : checkRange checkNRow {dK} 0 = true :=\n  {n_proof}")
    out.append("")

    out.append(f"""theorem band{b_idx}_bound {{n : ℕ}} (μ : FinDist (Word n)) (coord : Fin n)
    (hm : (61 : ℝ) / 100 ≤ (μ.map (fun x => x coord)).p false)
    (he_lo : ({lo_num} : ℝ) / 1000 ≤ e_site μ coord)
    (he_hi : e_site μ coord ≤ ({hi_num} : ℝ) / 1000) :
    (1 : ℝ) / 2000 * e_site μ coord ≤ S_site μ coord := by
  refine band_sound data (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ μ coord hm he_lo he_hi
  · intro k hk
    have h := checkRange_spec _ {dK} 0 k (Nat.zero_le _) (by dsimp [data] at hk; omega) hnodes_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hk
    rcases h with hge | hok
    · omega
    · exact hok
  · intro j hj
    have h := checkRange_spec _ {dK} 0 j (Nat.zero_le _) (by dsimp [data] at hj; omega) hinter_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hj
    rcases h with hge | hok
    · omega
    · exact hok
  · intro v hv
    have h := checkRange_spec _ {dV} 0 v (Nat.zero_le _) (by dsimp [data] at hv; omega) hverts_chk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    dsimp [data] at hv
    rcases h with hge | hok
    · omega
    · exact hok
  · intro j k hj hkj
    refine ⟨wit j k, ?_⟩
    have hrow := checkRange_spec checkVRow {dV} 0 j (Nat.zero_le _) (by dsimp [data] at hj; omega) hvpairs_chk
    dsimp [data] at hj
    simp only [checkVRow, show ¬ ({V} ≤ j) by omega, ↓reduceIte] at hrow
    have h := checkRange_spec _ {dV} 0 k (Nat.zero_le _) (by omega) hrow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hgt | hok
    · omega
    · exact hok
  · intro i j hij hj
    have hrow := checkRange_spec checkNRow {dK} 0 i (Nat.zero_le _) (by dsimp [data] at hj; omega) hnpairs_chk
    dsimp [data] at hj
    simp only [checkNRow, show ¬ ({K} ≤ i) by omega, ↓reduceIte] at hrow
    have h := checkRange_spec _ {dK} 0 j (Nat.zero_le _) (by omega) hrow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hbad | hok
    · omega
    · exact hok

end C6.Band{b_idx}
""")

    out_path = OUT_DIR / f"CertData{b_idx}.lean"
    out_path.write_text("\n".join(out), encoding="utf-8")
    print(f"  Wrote {out_path} ({out_path.stat().st_size:,} bytes)")


def main() -> None:
    bands = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    assert len(bands) == 6
    for i, b in enumerate(bands):
        emit_band(i, b)


if __name__ == "__main__":
    main()
