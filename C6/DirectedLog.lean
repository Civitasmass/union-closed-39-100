/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Directed Integer Logarithms (`C6.DirectedLog`)

Provides a zero-loop, 128-entry table-backed lower bound `quicklogLo a b : ℤ`
satisfying `(quicklogLo a b : ℝ) / UNIT ≤ Real.log (a / b)` for all positive
integers `a, b`, proved purely via elementary `deriv` + `monotoneOn_of_deriv_nonneg`
inside Lean's kernel.
-/

@[expose] public section

namespace C6

/-- Fixed log scale `10^9`. -/
def UNIT : ℕ := 1000000000

/-- Binary entropy `h(x) = -x log x - (1 - x) log (1 - x)` using Mathlib's `Real.negMulLog`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp [binEnt, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_eq {x : ℝ} : binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp only [binEnt, Real.negMulLog]; ring

/-- 6-term floored `2 atanh((a-b)/(a+b))` series for `b ≤ a ≤ 2*b`. -/
def reducedLogLo (a b : ℕ) : ℕ :=
  let u := a - b
  let v := a + b
  let p1 := UNIT * u / v
  let p3 := p1 * u * u / (v * v)
  let p5 := p3 * u * u / (v * v)
  let p7 := p5 * u * u / (v * v)
  let p9 := p7 * u * u / (v * v)
  let p11 := p9 * u * u / (v * v)
  2 * (p1 / 1) + 2 * (p3 / 3) + 2 * (p5 / 5) + 2 * (p7 / 7) + 2 * (p9 / 9) + 2 * (p11 / 11)

def LOG2_LO : ℕ := 693147072
def LOG2_HI : ℕ := 693147183

lemma LOG2_LO_eq : LOG2_LO = reducedLogLo 2 1 := by decide

/-- Precomputed 129-entry table for `reducedLogLo (128 + i) 128`, `0 ≤ i ≤ 128`.
Split by `i / 8` and `i % 8` so kernel reduction depth is tiny (≤ 17). -/
def logTab (i : ℕ) : ℕ :=
  match i / 8, i % 8 with
  |  0, 0 => 0          |  0, 1 => 7782138    |  0, 2 => 15504184   |  0, 3 => 23167058
  |  0, 4 => 30771656   |  0, 5 => 38318862   |  0, 6 => 45809534   |  0, 7 => 53244512
  |  1, 0 => 60624620   |  1, 1 => 67950660   |  1, 2 => 75223418   |  1, 3 => 82443664
  |  1, 4 => 89612154   |  1, 5 => 96729622   |  1, 6 => 103796788  |  1, 7 => 110814362
  |  2, 0 => 117783032  |  2, 1 => 124703476  |  2, 2 => 131576352  |  2, 3 => 138402320
  |  2, 4 => 145182006  |  2, 5 => 151916038  |  2, 6 => 158605024  |  2, 7 => 165249568
  |  3, 0 => 171850252  |  3, 1 => 178407654  |  3, 2 => 184922336  |  3, 3 => 191394848
  |  3, 4 => 197825740  |  3, 5 => 204215536  |  3, 6 => 210564762  |  3, 7 => 216873934
  |  4, 0 => 223143548  |  4, 1 => 229374098  |  4, 2 => 235566068  |  4, 3 => 241719932
  |  4, 4 => 247836158  |  4, 5 => 253915204  |  4, 6 => 259957520  |  4, 7 => 265963542
  |  5, 0 => 271933712  |  5, 1 => 277868448  |  5, 2 => 283768168  |  5, 3 => 289633288
  |  5, 4 => 295464208  |  5, 5 => 301261326  |  5, 6 => 307025028  |  5, 7 => 312755702
  |  6, 0 => 318453724  |  6, 1 => 324119462  |  6, 2 => 329753282  |  6, 3 => 335355534
  |  6, 4 => 340926582  |  6, 5 => 346466762  |  6, 6 => 351976418  |  6, 7 => 357455882
  |  7, 0 => 362905488  |  7, 1 => 368325554  |  7, 2 => 373716404  |  7, 3 => 379078346
  |  7, 4 => 384411694  |  7, 5 => 389716746  |  7, 6 => 394993802  |  7, 7 => 400243156
  |  8, 0 => 405465102  |  8, 1 => 410659920  |  8, 2 => 415827890  |  8, 3 => 420969288
  |  8, 4 => 426084390  |  8, 5 => 431173458  |  8, 6 => 436236760  |  8, 7 => 441274554
  |  9, 0 => 446287096  |  9, 1 => 451274636  |  9, 2 => 456237428  |  9, 3 => 461175706
  |  9, 4 => 466089722  |  9, 5 => 470979710  |  9, 6 => 475845898  |  9, 7 => 480688520
  | 10, 0 => 485507810  | 10, 1 => 490303982  | 10, 2 => 495077260  | 10, 3 => 499827864
  | 10, 4 => 504556004  | 10, 5 => 509261892  | 10, 6 => 513945742  | 10, 7 => 518607754
  | 11, 0 => 523248134  | 11, 1 => 527867080  | 11, 2 => 532464788  | 11, 3 => 537041454
  | 11, 4 => 541597274  | 11, 5 => 546132424  | 11, 6 => 550647106  | 11, 7 => 555141494
  | 12, 0 => 559615774  | 12, 1 => 564070124  | 12, 2 => 568504722  | 12, 3 => 572919740
  | 12, 4 => 577315346  | 12, 5 => 581691722  | 12, 6 => 586049026  | 12, 7 => 590387424
  | 13, 0 => 594707086  | 13, 1 => 599008166  | 13, 2 => 603290826  | 13, 3 => 607555224
  | 13, 4 => 611801512  | 13, 5 => 616029844  | 13, 6 => 620240378  | 13, 7 => 624433256
  | 14, 0 => 628608622  | 14, 1 => 632766626  | 14, 2 => 636907418  | 14, 3 => 641031132
  | 14, 4 => 645137910  | 14, 5 => 649227892  | 14, 6 => 653301214  | 14, 7 => 657358010
  | 15, 0 => 661398416  | 15, 1 => 665422562  | 15, 2 => 669430576  | 15, 3 => 673422594
  | 15, 4 => 677398738  | 15, 5 => 681359130  | 15, 6 => 685303902  | 15, 7 => 689233178
  | 16, 0 => 693147072
  | _, _ => 0

private def checkTabTree : ℕ → ℕ → Bool
  | 0, i => i ≥ 129 || (logTab i ≤ reducedLogLo (128 + i) 128)
  | d + 1, lo => checkTabTree d lo && checkTabTree d (lo + 2 ^ d)

private lemma checkTabTree_8 : checkTabTree 8 0 = true := by decide

private lemma checkTabTree_spec : ∀ d lo i, lo ≤ i → i < lo + 2 ^ d → i < 129 →
    checkTabTree d lo = true → logTab i ≤ reducedLogLo (128 + i) 128
  | 0, lo, i, hlo, hhi, h129, h => by
      have hi : i = lo := by omega
      subst hi
      simp only [checkTabTree, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hle
      · omega
      · exact hle
  | d + 1, lo, i, hlo, hhi, h129, h => by
      simp only [checkTabTree, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkTabTree_spec d lo i hlo hmid h129 h.1
      · have hhi' : i < (lo + 2 ^ d) + 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        exact checkTabTree_spec d (lo + 2 ^ d) i (by omega) hhi' h129 h.2

lemma log_tab_le_reducedLogLo {i : ℕ} (hi : i < 129) :
    logTab i ≤ reducedLogLo (128 + i) 128 :=
  checkTabTree_spec 8 0 i (Nat.zero_le _) (by omega) hi checkTabTree_8

/-- Zero-loop lower bound on `UNIT * log(a / b)` for positive `a, b`. -/
def quicklogLo (a b : ℕ) : ℤ :=
  let k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  let a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  let b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  let a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  let k : ℤ := if a1 < b1 then k0 - 1 else k0
  let j : ℕ := (a2 * 128) / b1
  let v : ℕ := j * b1
  let t : ℕ := ((a2 * 128 - v) * UNIT) / v
  let t2 : ℕ := (t * t + 2 * UNIT - 1) / (2 * UNIT)
  let kterm : ℤ := if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ)
  (logTab (j - 128) : ℤ) + kterm + (t : ℤ) - (t2 : ℤ)

/-! ### Elementary analytic inequalities via `monotoneOn_of_deriv_nonneg` -/

lemma log_one_add_ge_sub_sq {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      simpa using hadd.log h1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hsub := (hasDerivAt_id' x).fun_sub hsq
      have hval : (1 : ℝ) - 2 * x ^ 1 / 2 = 1 - x := by ring
      rwa [hval] at hsub
    have hdiff := hd1.fun_sub hd2
    have hval : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by field_simp [h1.ne']; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      positivity
  have h0 : f 0 ≤ f t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simp only [f, add_zero, Real.log_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  linarith

private lemma hasDerivAt_poly6 (u : ℝ) :
    HasDerivAt
      (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11))
      (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id' u
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * u ^ 2 / 3) u := (hasDerivAt_pow 3 u).div_const 3
  have h5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (5 * u ^ 4 / 5) u := (hasDerivAt_pow 5 u).div_const 5
  have h7 : HasDerivAt (fun u : ℝ => u ^ 7 / 7) (7 * u ^ 6 / 7) u := (hasDerivAt_pow 7 u).div_const 7
  have h9 : HasDerivAt (fun u : ℝ => u ^ 9 / 9) (9 * u ^ 8 / 9) u := (hasDerivAt_pow 9 u).div_const 9
  have h11 : HasDerivAt (fun u : ℝ => u ^ 11 / 11) (11 * u ^ 10 / 11) u := (hasDerivAt_pow 11 u).div_const 11
  have hsum := (((((h1.fun_add h3).fun_add h5).fun_add h7).fun_add h9).fun_add h11).const_mul 2
  have hval :
      2 * (1 + 3 * u ^ 2 / 3 + 5 * u ^ 4 / 5 + 7 * u ^ 6 / 7 + 9 * u ^ 8 / 9 + 11 * u ^ 10 / 11) =
      2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) := by ring
  rwa [hval] at hsum

private lemma hasDerivAt_log_ratio {u : ℝ} (hp1 : 0 < 1 + u) (hm1 : 0 < 1 - u) :
    HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - u ^ 2)) u := by
  have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + u)) u := by
    have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    simpa using hadd.log hp1.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    simpa using hsub.log hm1.ne'
  have hdiff := hd1.fun_sub hd2
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    field_simp [hp1.ne', hm1.ne', hsq]; ring
  rwa [hval] at hdiff

lemma log_div_ge_series6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)
      ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun u =>
    (Real.log (1 + u) - Real.log (1 - u)) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11)
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * u ^ 12 / (1 - u ^ 2)) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdiff := (hasDerivAt_log_ratio hp1 hm1).fun_sub (hasDerivAt_poly6 u)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) =
        2 * u ^ 12 / (1 - u ^ 2) := by field_simp [hsq]; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      positivity
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

lemma log_div_le_series6_rem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11) +
        (9 / 4) * x ^ 13 / 13 := by
  let h : ℝ → ℝ := fun u =>
    (2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11) +
      (9 / 4) * u ^ 13 / 13) - (Real.log (1 + u) - Real.log (1 - u))
  have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt h (u ^ 12 * (9 / 4 - 2 / (1 - u ^ 2))) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hd4 : HasDerivAt (fun u : ℝ => (9 / 4 : ℝ) * u ^ 13 / 13) ((9 / 4) * u ^ 12) u := by
      have hr := ((hasDerivAt_pow 13 u).const_mul (9 / 4 : ℝ)).div_const 13
      have hval : (9 / 4 : ℝ) * ((13 : ℕ) * u ^ (13 - 1)) / 13 = (9 / 4) * u ^ 12 := by
        norm_num; ring
      rwa [hval] at hr
    have hdiff := ((hasDerivAt_poly6 u).fun_add hd4).fun_sub (hasDerivAt_log_ratio hp1 hm1)
    have hval : 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + 9 / 4 * u ^ 12 -
        2 / (1 - u ^ 2) = u ^ 12 * (9 / 4 - 2 / (1 - u ^ 2)) := by
      field_simp [hsq]; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hu
      rw [(hh_deriv u hu').deriv]
      have hden : 8 / 9 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      have hden_pos : 0 < 1 - u ^ 2 := by linarith
      have hle : 2 / (1 - u ^ 2) ≤ 9 / 4 := by
        rw [div_le_iff₀ hden_pos]; linarith
      exact mul_nonneg (by positivity) (by linarith)
  have h0 : h 0 ≤ h x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
  rw [hh0] at h0
  dsimp only [h] at h0
  linarith

lemma log_two_le_LOG2_HI : Real.log 2 ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) := by
  have h1 := log_div_le_series6_rem (x := (1 : ℝ) / 3) (by norm_num) le_rfl
  have h2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2] at h1
  refine h1.trans ?_
  norm_num [LOG2_HI, UNIT]

private lemma nat_div_le_real_div (m n : ℕ) : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hn)]
    exact_mod_cast Nat.div_mul_le_self m n

lemma reducedLogLo_le_log {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (reducedLogLo a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let u : ℕ := a - b
  let v : ℕ := a + b
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  let x : ℝ := (u : ℝ) / (v : ℝ)
  have hu_cast : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hv_cast : (v : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one hv_pos, hu_cast, hv_cast]
    linarith [Nat.cast_pos (α := ℝ).mpr hb]
  have hab_eq : (a : ℝ) / (b : ℝ) = (1 + x) / (1 - x) := by
    have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb).ne'
    simp only [x, hu_cast, hv_cast]
    field_simp [hbR, hv_pos.ne']; ring
  let p1 := UNIT * u / v
  let p3 := p1 * u * u / (v * v)
  let p5 := p3 * u * u / (v * v)
  let p7 := p5 * u * u / (v * v)
  let p9 := p7 * u * u / (v * v)
  let p11 := p9 * u * u / (v * v)
  have hp1 : (p1 : ℝ) ≤ (UNIT : ℝ) * x := by
    simpa [p1, x, mul_div_assoc] using nat_div_le_real_div (UNIT * u) v
  have hstep : ∀ (p : ℕ) (r : ℝ), (p : ℝ) ≤ r →
      ((p * u * u / (v * v) : ℕ) : ℝ) ≤ r * x ^ 2 := by
    intro p r hpr
    have h1 := nat_div_le_real_div (p * u * u) (v * v)
    push_cast at h1
    have hx2 : (u : ℝ) * (u : ℝ) / ((v : ℝ) * (v : ℝ)) = x ^ 2 := by
      simp [x]; ring
    calc ((p * u * u / (v * v) : ℕ) : ℝ)
        ≤ (p : ℝ) * (u : ℝ) * (u : ℝ) / ((v : ℝ) * (v : ℝ)) := h1
      _ = (p : ℝ) * x ^ 2 := by rw [← hx2]; ring
      _ ≤ r * x ^ 2 := mul_le_mul_of_nonneg_right hpr (sq_nonneg x)
  have hp3 : (p3 : ℝ) ≤ (UNIT : ℝ) * x ^ 3 :=
    (hstep p1 ((UNIT : ℝ) * x) hp1).trans_eq (by ring)
  have hp5 : (p5 : ℝ) ≤ (UNIT : ℝ) * x ^ 5 :=
    (hstep p3 ((UNIT : ℝ) * x ^ 3) hp3).trans_eq (by ring)
  have hp7 : (p7 : ℝ) ≤ (UNIT : ℝ) * x ^ 7 :=
    (hstep p5 ((UNIT : ℝ) * x ^ 5) hp5).trans_eq (by ring)
  have hp9 : (p9 : ℝ) ≤ (UNIT : ℝ) * x ^ 9 :=
    (hstep p7 ((UNIT : ℝ) * x ^ 7) hp7).trans_eq (by ring)
  have hp11 : (p11 : ℝ) ≤ (UNIT : ℝ) * x ^ 11 :=
    (hstep p9 ((UNIT : ℝ) * x ^ 9) hp9).trans_eq (by ring)
  have hterm : ∀ (p k : ℕ) (r : ℝ), 0 < k → (p : ℝ) ≤ r →
      ((2 * (p / k) : ℕ) : ℝ) ≤ 2 * (r / (k : ℝ)) := by
    intro p k r hk hpr
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos (α := ℝ).mpr hk
    have h1 := nat_div_le_real_div p k
    push_cast
    have : (p : ℝ) / (k : ℝ) ≤ r / (k : ℝ) := div_le_div_of_nonneg_right hpr hkR.le
    linarith
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hsum : (reducedLogLo a b : ℝ) ≤
      (UNIT : ℝ) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)) := by
    have t1 := hterm p1 1 ((UNIT : ℝ) * x) (by norm_num) hp1
    have t3 := hterm p3 3 ((UNIT : ℝ) * x ^ 3) (by norm_num) hp3
    have t5 := hterm p5 5 ((UNIT : ℝ) * x ^ 5) (by norm_num) hp5
    have t7 := hterm p7 7 ((UNIT : ℝ) * x ^ 7) (by norm_num) hp7
    have t9 := hterm p9 9 ((UNIT : ℝ) * x ^ 9) (by norm_num) hp9
    have t11 := hterm p11 11 ((UNIT : ℝ) * x ^ 11) (by norm_num) hp11
    change (((2 * (p1 / 1) + 2 * (p3 / 3) + 2 * (p5 / 5) + 2 * (p7 / 7) +
      2 * (p9 / 9) + 2 * (p11 / 11) : ℕ) : ℝ)) ≤ _
    push_cast at t1 t3 t5 t7 t9 t11 ⊢
    linarith
  rw [hab_eq, div_le_iff₀ hU_pos]
  calc (reducedLogLo a b : ℝ)
      ≤ (UNIT : ℝ) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)) := hsum
    _ ≤ (UNIT : ℝ) * Real.log ((1 + x) / (1 - x)) :=
        mul_le_mul_of_nonneg_left (log_div_ge_series6 hx0 hx1) hU_pos.le
    _ = Real.log ((1 + x) / (1 - x)) * (UNIT : ℝ) := mul_comm _ _

lemma LOG2_LO_le_log_two : (LOG2_LO : ℝ) / (UNIT : ℝ) ≤ Real.log 2 := by
  rw [LOG2_LO_eq]
  simpa using reducedLogLo_le_log (a := 2) (b := 1) (by norm_num) (by norm_num)

private lemma zpow_two_rel (a b : ℕ) (k0 : ℤ) (hb : (b : ℝ) ≠ 0) :
    (((if k0 < 0 then a * 2 ^ k0.natAbs else a : ℕ) : ℝ) /
      ((if k0 < 0 then b else b * 2 ^ k0.natAbs : ℕ) : ℝ)) * (2 : ℝ) ^ k0 =
      (a : ℝ) / (b : ℝ) := by
  by_cases hlt : k0 < 0
  · simp only [hlt, ↓reduceIte]
    have hpow : (2 : ℝ) ^ k0 = ((2 : ℝ) ^ k0.natAbs)⁻¹ := by
      have hk : k0 = -(k0.natAbs : ℤ) := by omega
      conv_lhs => rw [hk]
      rw [zpow_neg, zpow_natCast]
    rw [hpow]
    push_cast
    have h2 : ((2 : ℝ) ^ k0.natAbs) ≠ 0 := by positivity
    field_simp [hb, h2]
  · simp only [hlt, ↓reduceIte]
    have hpow : (2 : ℝ) ^ k0 = (2 : ℝ) ^ k0.natAbs := by
      have hk : k0 = (k0.natAbs : ℤ) := by omega
      conv_lhs => rw [hk]
      rw [zpow_natCast]
    rw [hpow]
    push_cast
    have h2 : ((2 : ℝ) ^ k0.natAbs) ≠ 0 := by positivity
    field_simp [hb, h2]

private lemma zpow_two_step (a1 b1 : ℕ) (k0 : ℤ) :
    (((if a1 < b1 then 2 * a1 else a1 : ℕ) : ℝ) / (b1 : ℝ)) *
      (2 : ℝ) ^ (if a1 < b1 then k0 - 1 else k0) =
    ((a1 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k0 := by
  split_ifs
  · rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    push_cast; ring
  · rfl

private lemma sq_div_two_le_ceil (t U : ℕ) (hU : 0 < U) :
    ((t : ℝ) / (U : ℝ)) ^ 2 / 2 ≤ (((t * t + 2 * U - 1) / (2 * U) : ℕ) : ℝ) / (U : ℝ) := by
  have hceil : t * t ≤ ((t * t + 2 * U - 1) / (2 * U)) * (2 * U) := by
    have hpos : 0 < 2 * U := by omega
    have := Nat.lt_div_mul_add (a := t * t + 2 * U - 1) hpos
    omega
  have hceilR : (t : ℝ) * (t : ℝ) ≤
      (((t * t + 2 * U - 1) / (2 * U) : ℕ) : ℝ) * (2 * (U : ℝ)) := by
    exact_mod_cast hceil
  have hUR : (0 : ℝ) < (U : ℝ) := Nat.cast_pos (α := ℝ).mpr hU
  have h2U : (0 : ℝ) < (U : ℝ) ^ 2 * 2 := by positivity
  rw [div_pow, div_div, div_le_div_iff₀ h2U hUR]
  nlinarith

private lemma combine_quicklog (L : ℕ) (K : ℤ) (t t2 U : ℕ) (A B C : ℝ)
    (hA : (L : ℝ) / (U : ℝ) ≤ A) (hB : (K : ℝ) / (U : ℝ) ≤ B)
    (hC : ((t : ℝ) - (t2 : ℝ)) / (U : ℝ) ≤ C) :
    (((L : ℤ) + K + (t : ℤ) - (t2 : ℤ) : ℤ) : ℝ) / (U : ℝ) ≤ A + B + C := by
  push_cast
  have h : ((L : ℝ) + (K : ℝ) + (t : ℝ) - (t2 : ℝ)) / (U : ℝ) =
      (L : ℝ) / (U : ℝ) + (K : ℝ) / (U : ℝ) + ((t : ℝ) - (t2 : ℝ)) / (U : ℝ) := by ring
  rw [h]; linarith

/-- Main directed-log soundness theorem: `(quicklogLo a b : ℝ) / UNIT ≤ Real.log (a / b)`. -/
theorem quicklogLo_le_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((quicklogLo a b : ℤ) : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  unfold quicklogLo
  dsimp only
  set k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  set a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  set b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  set a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  set k : ℤ := if a1 < b1 then k0 - 1 else k0
  set j : ℕ := (a2 * 128) / b1
  set v : ℕ := j * b1
  set t : ℕ := ((a2 * 128 - v) * UNIT) / v
  set t2 : ℕ := (t * t + 2 * UNIT - 1) / (2 * UNIT)
  set kterm : ℤ := if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ)
  have ha_lo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha.ne'
  have ha_hi : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha.ne').mp (Nat.lt_succ_self _)
  have hb_lo : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb.ne'
  have hb_hi : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb.ne').mp (Nat.lt_succ_self _)
  have hb1_pos : 0 < b1 := by
    dsimp only [b1]; split_ifs <;> positivity
  have ha1_pos : 0 < a1 := by
    dsimp only [a1]; split_ifs <;> positivity
  have hratio1 : b1 < 2 * a1 ∧ a1 < 2 * b1 := by
    dsimp only [a1, b1, k0]
    by_cases hlt : (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0
    · have hna : Nat.log2 a < Nat.log2 b := by omega
      have habs : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 b - Nat.log2 a := by omega
      simp only [hlt, ↓reduceIte, habs]
      constructor
      · calc b < 2 ^ (Nat.log2 b + 1) := hb_hi
          _ = 2 * (2 ^ Nat.log2 a * 2 ^ (Nat.log2 b - Nat.log2 a)) := by
              rw [← pow_add, Nat.add_sub_cancel' hna.le, pow_succ']
          _ ≤ 2 * (a * 2 ^ (Nat.log2 b - Nat.log2 a)) := by gcongr
      · calc a * 2 ^ (Nat.log2 b - Nat.log2 a)
            < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b - Nat.log2 a) := by gcongr
          _ = 2 * 2 ^ Nat.log2 b := by
              rw [pow_succ', mul_assoc, ← pow_add, Nat.add_sub_cancel' hna.le]
          _ ≤ 2 * b := by gcongr
    · have hnb : Nat.log2 b ≤ Nat.log2 a := by omega
      have habs : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 a - Nat.log2 b := by omega
      simp only [hlt, ↓reduceIte, habs]
      constructor
      · calc b * 2 ^ (Nat.log2 a - Nat.log2 b)
            < 2 ^ (Nat.log2 b + 1) * 2 ^ (Nat.log2 a - Nat.log2 b) := by gcongr
          _ = 2 * 2 ^ Nat.log2 a := by
              rw [pow_succ', mul_assoc, ← pow_add, Nat.add_sub_cancel' hnb]
          _ ≤ 2 * a := by gcongr
      · calc a < 2 ^ (Nat.log2 a + 1) := ha_hi
          _ = 2 * (2 ^ Nat.log2 b * 2 ^ (Nat.log2 a - Nat.log2 b)) := by
              rw [← pow_add, Nat.add_sub_cancel' hnb, pow_succ']
          _ ≤ 2 * (b * 2 ^ (Nat.log2 a - Nat.log2 b)) := by gcongr
  have hba2 : b1 ≤ a2 := by
    dsimp only [a2]; split_ifs with h <;> omega
  have ha2b : a2 < 2 * b1 := by
    dsimp only [a2]; split_ifs with h <;> omega
  have hlog_split : Real.log ((a : ℝ) / (b : ℝ)) =
      Real.log ((a2 : ℝ) / (b1 : ℝ)) + (k : ℝ) * Real.log 2 := by
    have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb).ne'
    have hpow_rel : ((a : ℝ) / (b : ℝ)) = ((a2 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k := by
      have h1 := zpow_two_rel a b k0 hbR
      have h2 := zpow_two_step a1 b1 k0
      exact (h2.trans h1).symm
    rw [hpow_rel, Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  have hj_lo : 128 ≤ j := by
    dsimp only [j]
    exact (Nat.le_div_iff_mul_le hb1_pos).mpr (by nlinarith)
  have hj_hi : j < 256 := by
    dsimp only [j]
    exact (Nat.div_lt_iff_lt_mul hb1_pos).mpr (by omega)
  have hj_sub : j - 128 < 129 := by omega
  have hv_pos : 0 < v := Nat.mul_pos (by omega) hb1_pos
  have hv_le : v ≤ a2 * 128 := Nat.div_mul_le_self (a2 * 128) b1
  let t_true : ℝ := ((a2 * 128 - v : ℕ) : ℝ) / (v : ℝ)
  have ht_true_nonneg : 0 ≤ t_true := by positivity
  have hfactor : (a2 : ℝ) / (b1 : ℝ) = ((j : ℝ) / 128) * (1 + t_true) := by
    have hb1R : (b1 : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb1_pos).ne'
    have hjR : (j : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < j)).ne'
    have hvR : (v : ℝ) = (j : ℝ) * (b1 : ℝ) := by dsimp only [v]; push_cast; rfl
    have hsub : ((a2 * 128 - v : ℕ) : ℝ) = (a2 : ℝ) * 128 - (v : ℝ) := by
      rw [Nat.cast_sub hv_le]; push_cast; rfl
    simp only [t_true, hsub, hvR]
    field_simp [hb1R, hjR]; ring
  have hlog_a2 : Real.log ((a2 : ℝ) / (b1 : ℝ)) =
      Real.log ((j : ℝ) / 128) + Real.log (1 + t_true) := by
    rw [hfactor, Real.log_mul (by positivity) (by linarith)]
  have hA : (logTab (j - 128) : ℝ) / (UNIT : ℝ) ≤ Real.log ((j : ℝ) / 128) := by
    have h1 : (logTab (j - 128) : ℝ) ≤ (reducedLogLo (128 + (j - 128)) 128 : ℝ) :=
      Nat.cast_le.mpr (log_tab_le_reducedLogLo hj_sub)
    have hj_eq : 128 + (j - 128) = j := by omega
    rw [hj_eq] at h1
    have h2 := reducedLogLo_le_log (a := j) (b := 128) (by norm_num) hj_lo
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    calc (logTab (j - 128) : ℝ) / (UNIT : ℝ)
        ≤ (reducedLogLo j 128 : ℝ) / (UNIT : ℝ) := div_le_div_of_nonneg_right h1 hU.le
      _ ≤ Real.log ((j : ℝ) / 128) := by simpa using h2
  have hB : (kterm : ℝ) / (UNIT : ℝ) ≤ (k : ℝ) * Real.log 2 := by
    dsimp only [kterm]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      rw [mul_div_assoc]
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_left LOG2_LO_le_log_two hkR
    · simp only [hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      rw [mul_div_assoc]
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
      exact mul_le_mul_of_nonpos_left log_two_le_LOG2_HI hkR
  have hC : ((t : ℝ) - (t2 : ℝ)) / (UNIT : ℝ) ≤ Real.log (1 + t_true) := by
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    have ht_le : (t : ℝ) / (UNIT : ℝ) ≤ t_true := by
      dsimp only [t, t_true]
      have h1 := nat_div_le_real_div ((a2 * 128 - v) * UNIT) v
      push_cast at h1
      rw [div_le_iff₀ hU]
      calc (((a2 * 128 - v) * UNIT / v : ℕ) : ℝ)
          ≤ ((a2 * 128 - v : ℕ) : ℝ) * (UNIT : ℝ) / (v : ℝ) := h1
        _ = ((a2 * 128 - v : ℕ) : ℝ) / (v : ℝ) * (UNIT : ℝ) := by ring
    have ht2_ge : ((t : ℝ) / (UNIT : ℝ)) ^ 2 / 2 ≤ (t2 : ℝ) / (UNIT : ℝ) :=
      sq_div_two_le_ceil t UNIT (by norm_num [UNIT])
    have hlog_mono : Real.log (1 + (t : ℝ) / (UNIT : ℝ)) ≤ Real.log (1 + t_true) :=
      Real.log_le_log (by positivity) (by linarith)
    have hquad := log_one_add_ge_sub_sq (t := (t : ℝ) / (UNIT : ℝ)) (by positivity)
    rw [sub_div]
    linarith
  rw [hlog_split, hlog_a2]
  have hgoal := combine_quicklog (logTab (j - 128)) kterm t t2 UNIT
      (Real.log ((j : ℝ) / 128)) ((k : ℝ) * Real.log 2) (Real.log (1 + t_true)) hA hB hC
  linarith

/-- Integer lower bound on `n * UNIT * binEnt(x / n)`. -/
def hbLo (x n : ℕ) : ℤ :=
  if x = 0 ∨ x = n then 0
  else (x : ℤ) * quicklogLo n x + ((n - x : ℕ) : ℤ) * quicklogLo n (n - x)

/-- Integer upper bound on `n * UNIT * binEnt(x / n)`. -/
def hbHi (x n : ℕ) : ℤ :=
  if x = 0 ∨ x = n then 0
  else -((x : ℤ) * quicklogLo x n) - ((n - x : ℕ) : ℤ) * quicklogLo (n - x) n

lemma hbLo_le_binEnt {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    ((hbLo x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) ≤ binEnt ((x : ℝ) / (n : ℝ)) := by
  unfold hbLo
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := quicklogLo_le_log hn hx_pos
    have h2 := quicklogLo_le_log hn hnx_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos (α := ℝ).mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    have hlog1 : Real.log ((n : ℝ) / (x : ℝ)) = -Real.log ((x : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((n : ℝ) / ((n - x : ℕ) : ℝ)) = -Real.log (1 - (x : ℝ) / (n : ℝ)) := by
      rw [← hnx, ← Real.log_inv, inv_div]
    rw [hlog1] at h1; rw [hlog2] at h2
    rw [binEnt_eq]
    have hmul1 : ((x : ℝ) / (n : ℝ)) * ((quicklogLo n x : ℝ) / (UNIT : ℝ)) ≤
        -((x : ℝ) / (n : ℝ)) * Real.log ((x : ℝ) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
      linarith
    have hmul2 : (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo n (n - x) : ℝ) / (UNIT : ℝ)) ≤
        -(1 - (x : ℝ) / (n : ℝ)) * Real.log (1 - (x : ℝ) / (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 h1mx
      linarith
    push_cast
    have hrew : ((x : ℝ) * (quicklogLo n x : ℝ) + ((n - x : ℕ) : ℝ) * (quicklogLo n (n - x) : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        ((x : ℝ) / (n : ℝ)) * ((quicklogLo n x : ℝ) / (UNIT : ℝ)) +
        (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo n (n - x) : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]
    linarith

lemma binEnt_le_hbHi {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    binEnt ((x : ℝ) / (n : ℝ)) ≤ ((hbHi x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) := by
  unfold hbHi
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := quicklogLo_le_log hx_pos hn
    have h2 := quicklogLo_le_log hnx_pos hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos (α := ℝ).mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    rw [hnx] at h2
    rw [binEnt_eq]
    have hmul1 : -((x : ℝ) / (n : ℝ)) * Real.log ((x : ℝ) / (n : ℝ)) ≤
        -((x : ℝ) / (n : ℝ)) * ((quicklogLo x n : ℝ) / (UNIT : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
      linarith
    have hmul2 : -(1 - (x : ℝ) / (n : ℝ)) * Real.log (1 - (x : ℝ) / (n : ℝ)) ≤
        -(1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo (n - x) n : ℝ) / (UNIT : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 h1mx
      linarith
    push_cast
    have hrew : (-((x : ℝ) * (quicklogLo x n : ℝ)) - ((n - x : ℕ) : ℝ) * (quicklogLo (n - x) n : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        -((x : ℝ) / (n : ℝ)) * ((quicklogLo x n : ℝ) / (UNIT : ℝ)) -
        (1 - (x : ℝ) / (n : ℝ)) * ((quicklogLo (n - x) n : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]
    linarith

end C6
