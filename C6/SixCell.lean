/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6.Refinement
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Six-Cell Universal Table Certificate (`C6.SixCell`)

Formalizes the universal common-receipt table inequality (`b = 1`):
`∑ p, J.p p * log(t p.1 * v p.2) ≤ W_table J - J.ent`
via its equivalent bilinear predictor characterization `PredBound t v`, proves BOTH
sufficient integer tests (the `b = 1` exponent-4 shortcut and the 6-cell reference
witness test `w_c^4 * N_c(R) ≤ M^8 * R_c^4`), symmetry under return/arm swaps, and
closure under arbitrary convex combinations of verified vertices.
-/

@[expose] public section

open scoped BigOperators

namespace C6

/-- Group the 16 state pairs `(d, f)` (10 compatible) into 6 cells by cross-union output pattern. -/
def cellOf (p : Fin 4 × Fin 4) : Fin 6 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | _, _ => 5

/-- The `k`-th cross-union output bit on cell `c : Fin 6` (`false` = omit, `true` = present). -/
def cellBit (k : Fin 4) (c : Fin 6) : Bool :=
  decide (c.val ≠ 0 ∧ c.val ≠ k.val + 1)

lemma cellBit_cellOf {d f : Fin 4} (hc : isCompat d f = true) (k : Fin 4) :
    crossBit k d f = cellBit k (cellOf (d, f)) := by
  revert hc
  fin_cases d <;> fin_cases f <;> fin_cases k <;> decide

/-- Swap middle coordinates `(t 0, t 1, t 2, t 3) ↦ (t 0, t 2, t 1, t 3)`. -/
def swapMid {α : Type*} (t : Fin 4 → α) (s : Fin 4) : α :=
  match s.val with
  | 0 => t 0
  | 1 => t 2
  | 2 => t 1
  | _ => t 3

/-- Grouped 6-cell weights `B_c(t, v)` from two 4-vectors `t, v`. -/
def B_cell (t v : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  match c.val with
  | 0 => t 0 * v 0
  | 1 => t 1 * v 1
  | 2 => t 1 * v 2
  | 3 => t 2 * v 1
  | 4 => t 2 * v 2
  | _ => t 3 * (v 1 + v 2 + v 3) + (t 1 + t 2) * v 3

lemma B_cell_pos {t v : Fin 4 → ℝ} (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (c : Fin 6) :
    0 < B_cell t v c := by
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; have ht3 := ht 3
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  fin_cases c <;> simp [B_cell] <;> positivity

lemma B_cell_eq_sum (t v : Fin 4 → ℝ) (c : Fin 6) :
    B_cell t v c = ∑ p : Fin 4 × Fin 4,
      if isCompat p.1 p.2 = true ∧ cellOf p = c then t p.1 * v p.2 else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases c
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  · simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]; ring

/-- Integer 6-cell reference product `N_c(R)` matching `gen_lean_cert.py`'s `products(R)`. -/
def N_cell (R : Fin 6 → ℕ) (idx : Fin 6) : ℕ :=
  let n := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  let a := R 0 + R 1
  let b := R 0 + R 2
  let c := R 0 + R 3
  let d := R 0 + R 4
  let e := n - a
  let f := n - b
  let g := n - c
  let h := n - d
  match idx.val with
  | 0 => a * b * c * d
  | 1 => a * f * g * h
  | 2 => e * b * g * h
  | 3 => e * f * c * h
  | 4 => e * f * g * d
  | _ => e * f * g * h

/-- Single binary predictor factor on cell `c` for output `k`. -/
def predFactor (r : Fin 4 → ℝ) (k : Fin 4) (c : Fin 6) : ℝ :=
  if cellBit k c = false then r k else 1 - r k

/-- Geometric mean of the four binary predictor probabilities on cell `c`. -/
noncomputable def geomPred (r : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  (∏ k : Fin 4, predFactor r k c) ^ ((1 : ℝ) / 4)

lemma predFactor_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (k : Fin 4) (c : Fin 6) :
    0 ≤ predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma predFactor_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (k : Fin 4) (c : Fin 6) :
    0 < predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma geomPred_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    0 ≤ geomPred r c :=
  Real.rpow_nonneg (Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c) _

lemma geomPred_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (c : Fin 6) :
    0 < geomPred r c :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => predFactor_pos hr k c) _

lemma geomPred_pow_four {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    geomPred r c ^ 4 = ∏ k : Fin 4, predFactor r k c := by
  unfold geomPred
  have hnn : 0 ≤ ∏ k : Fin 4, predFactor r k c :=
    Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma log_geomPred_eq {r : Fin 4 → ℝ} {c : Fin 6}
    (hpos : ∀ k : Fin 4, 0 < predFactor r k c) :
    Real.log (geomPred r c) = (1 / 4 : ℝ) * ∑ k : Fin 4, Real.log (predFactor r k c) := by
  unfold geomPred
  have hprod : 0 < ∏ k : Fin 4, predFactor r k c := Finset.prod_pos fun k _ => hpos k
  rw [Real.log_rpow hprod, Real.log_prod fun k _ => (hpos k).ne']

/-- Universal table inequality on all compatible 10-cell tables `J`. -/
def TableBound (t v : Fin 4 → ℝ) : Prop :=
  ∀ J : FinDist (Fin 4 × Fin 4),
    (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
    ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) ≤ W_table J - J.ent

/-- Equivalent bilinear predictor condition on all `r ∈ (0, 1)^4`. -/
def PredBound (t v : Fin 4 → ℝ) : Prop :=
  ∀ r : Fin 4 → ℝ, (∀ k, 0 < r k ∧ r k < 1) →
    ∑ c : Fin 6, B_cell t v c * geomPred r c ≤ 1

/-! ### Equivalence `TableBound ↔ PredBound` -/

lemma cross_entropy_ge_binEnt {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    binEnt q ≤ -q * Real.log r - (1 - q) * Real.log (1 - r) :=
  binEnt_le_tangent hq0 hq1 hr0 hr1

lemma W_table_le_cross_entropy (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0)
    {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) :
    W_table J ≤ -∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p)) := by
  unfold W_table
  have hterm : ∀ k : Fin 4,
      J.H (fun p => crossBit k p.1 p.2) ≤
      -∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p)) := by
    intro k
    rw [FinDist.H, FinDist.ent_bool]
    set q := (J.map (fun p => crossBit k p.1 p.2)).p false
    have hq0 : 0 ≤ q := (J.map _).nonneg false
    have hq1 : q ≤ 1 := (J.map _).le_one false
    have hce := cross_entropy_ge_binEnt hq0 hq1 (hr k).1 (hr k).2
    have hsum_ce : -q * Real.log (r k) - (1 - q) * Real.log (1 - r k) =
        -∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p)) := by
      have h1mq : 1 - q = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0 := by
        have htot : q + (J.map (fun p => crossBit k p.1 p.2)).p true = 1 := by
          have := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
          simp only [Fintype.sum_bool, add_comm] at this; exact this
        have : 1 - q = (J.map (fun p => crossBit k p.1 p.2)).p true := by linarith
        rw [this]; rfl
      have hq_def : q = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0 := rfl
      rw [h1mq, hq_def, neg_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
        unfold predFactor
        cases cellBit k (cellOf p) <;> simp
      · have hnc : isCompat p.1 p.2 = false := Bool.eq_false_iff.mpr hc
        simp [hcompat p hnc]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hterm k
  have hRHS : (1 / 4 : ℝ) * ∑ k : Fin 4,
      (-∑ p : Fin 4 × Fin 4, J.p p * Real.log (predFactor r k (cellOf p))) =
      -∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p)) := by
    rw [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [log_geomPred_eq (fun k => predFactor_pos hr k (cellOf p)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem table_bound_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (hT : TableBound t v) : PredBound t v := by
  intro r hr
  set S : ℝ := ∑ c : Fin 6, B_cell t v c * geomPred r c
  have hS_pos : 0 < S := by
    have h0 : 0 < B_cell t v 0 * geomPred r 0 := mul_pos (B_cell_pos ht hv 0) (geomPred_pos hr 0)
    have hle : B_cell t v 0 * geomPred r 0 ≤ S :=
      Finset.single_le_sum
        (fun c _ => mul_nonneg (B_cell_pos ht hv c).le (geomPred_pos hr c).le) (Finset.mem_univ 0)
    linarith
  have hS_eq : ∑ p : Fin 4 × Fin 4,
      (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) = S := by
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) =
        ∑ c : Fin 6, if isCompat p.1 p.2 = true ∧ cellOf p = c then
          t p.1 * v p.2 * geomPred r c else 0 := by
      intro p
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [hc, true_and, ↓reduceIte]
        have : ∀ c : Fin 6, (if cellOf p = c then t p.1 * v p.2 * geomPred r c else 0) =
            if c = cellOf p then t p.1 * v p.2 * geomPred r (cellOf p) else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      · simp [hc]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [B_cell_eq_sum t v c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  let J : FinDist (Fin 4 × Fin 4) :=
    { p := fun p => if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) / S else 0
      nonneg := fun p => by
        split_ifs
        · exact div_nonneg (mul_nonneg (mul_nonneg (ht p.1).le (hv p.2).le) (geomPred_pos hr _).le) hS_pos.le
        · exact le_rfl
      sum_eq_one := by
        have hite : ∀ p : Fin 4 × Fin 4,
            (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) / S else 0) =
            (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred r (cellOf p) else 0) / S := by
          intro p; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_div, hS_eq, div_self hS_pos.ne'] }
  have hJ_compat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0 := by
    intro p hnc; simp [J, hnc]
  have h1 := hT J hJ_compat
  have h2 := W_table_le_cross_entropy J hJ_compat hr
  have hent : -J.ent = ∑ p : Fin 4 × Fin 4, J.p p *
      (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) := by
    unfold FinDist.ent
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : isCompat p.1 p.2 = true
    · have hJp : J.p p = t p.1 * v p.2 * geomPred r (cellOf p) / S := by simp [J, hc]
      have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
      have hg : 0 < geomPred r (cellOf p) := geomPred_pos hr _
      rw [Real.negMulLog, neg_mul, neg_neg]
      conv_lhs => rw [hJp]
      rw [Real.log_div (mul_pos htv hg).ne' hS_pos.ne', Real.log_mul htv.ne' hg.ne', ← hJp]
    · have hJp : J.p p = 0 := by simp [J, hc]
      simp [hJp]
  have hsum_expand : ∑ p : Fin 4 × Fin 4, J.p p *
      (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) =
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2)) +
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (geomPred r (cellOf p))) - Real.log S := by
    have : ∀ p : Fin 4 × Fin 4,
        J.p p * (Real.log (t p.1 * v p.2) + Real.log (geomPred r (cellOf p)) - Real.log S) =
        J.p p * Real.log (t p.1 * v p.2) + J.p p * Real.log (geomPred r (cellOf p)) -
          J.p p * Real.log S := fun _ => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, J.sum_eq_one, one_mul]
  have hlogS : Real.log S ≤ 0 := by linarith
  by_contra hgt
  have h1S : 1 < S := lt_of_not_ge hgt
  linarith [Real.log_pos h1S]

theorem PredBound_imp_table_bound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (hP : PredBound t v) : TableBound t v := by
  intro J hcompat
  let q : Fin 4 → ℝ := fun k => (J.map (fun p => crossBit k p.1 p.2)).p false
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => ⟨(J.map _).nonneg false, (J.map _).le_one false⟩
  -- Extend `∑ B_cell * geomPred ≤ 1` from `(0, 1)^4` to `q ∈ [0, 1]^4` by 1D continuity!
  have hsum_q : ∑ c : Fin 6, B_cell t v c * geomPred q c ≤ 1 := by
    let rε : ℝ → Fin 4 → ℝ := fun ε k => (1 - ε) * q k + ε * (1 / 2)
    let F : ℝ → ℝ := fun ε => ∑ c : Fin 6, B_cell t v c * geomPred (rε ε) c
    have hF_cont : Continuous F := by
      have hterm_cont : ∀ c : Fin 6, Continuous (fun ε => B_cell t v c * geomPred (rε ε) c) := by
        intro c
        refine continuous_const.mul ?_
        unfold geomPred
        refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        simp only [Fin.prod_univ_four]
        have hf : ∀ k : Fin 4, Continuous (fun ε => predFactor (rε ε) k c) := by
          intro k; unfold predFactor rε; split_ifs <;> fun_prop
        exact (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
      have hF_eq : F = fun ε =>
          B_cell t v 0 * geomPred (rε ε) 0 + B_cell t v 1 * geomPred (rε ε) 1 +
          B_cell t v 2 * geomPred (rε ε) 2 + B_cell t v 3 * geomPred (rε ε) 3 +
          B_cell t v 4 * geomPred (rε ε) 4 + B_cell t v 5 * geomPred (rε ε) 5 := by
        funext ε; simp only [F, Fin.sum_univ_six]
      rw [hF_eq]
      exact (((((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)).add
        (hterm_cont 3)).add (hterm_cont 4)).add (hterm_cont 5)
    have hF0 : F 0 = ∑ c : Fin 6, B_cell t v c * geomPred q c := by
      simp [F, rε]
    rw [← hF0]
    have hle_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, F ε ≤ 1 := by
      intro ε hε
      apply hP (rε ε)
      intro k
      rcases hq k with ⟨h0, h1⟩
      dsimp only [rε]
      constructor <;> nlinarith [hε.1, hε.2]
    have htend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (F 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        have heq : ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ => a + 1) =
            fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) := by
          funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rwa [heq] at hcomp
      exact (hF_cont.continuousAt.tendsto).comp h0
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => hle_pos _ ?_)
    constructor
    · positivity
    · have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_lt_one (by positivity)).mpr this
  -- On every `p` with `J.p p > 0`, every factor `predFactor q k (cellOf p) > 0`!
  have hfac_pos : ∀ p : Fin 4 × Fin 4, 0 < J.p p → ∀ k : Fin 4, 0 < predFactor q k (cellOf p) := by
    intro p hJp k
    have hc : isCompat p.1 p.2 = true := by
      by_contra h
      have h0 := hcompat p (Bool.eq_false_iff.mpr h)
      linarith
    have hbit := cellBit_cellOf hc k
    unfold predFactor
    split_ifs with hcb
    · have hcross : crossBit k p.1 p.2 = false := by rw [hbit, hcb]
      have hle : J.p p ≤ q k := by
        calc J.p p = (if crossBit k p.1 p.2 = false then J.p p else 0) := by simp [hcross]
          _ ≤ ∑ p' : Fin 4 × Fin 4, if crossBit k p'.1 p'.2 = false then J.p p' else 0 :=
            Finset.single_le_sum (f := fun p' => if crossBit k p'.1 p'.2 = false then J.p p' else 0)
              (fun p' _ => by split_ifs; exact J.nonneg p'; exact le_rfl) (Finset.mem_univ p)
      linarith
    · have hcb_t : cellBit k (cellOf p) = true := Bool.eq_true_of_not_eq_false hcb
      have hcross : crossBit k p.1 p.2 = true := by rw [hbit, hcb_t]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot
        linarith
      have hle : J.p p ≤ 1 - q k := by
        rw [h1mq]
        calc J.p p = (if crossBit k p.1 p.2 = true then J.p p else 0) := by simp [hcross]
          _ ≤ ∑ p' : Fin 4 × Fin 4, if crossBit k p'.1 p'.2 = true then J.p p' else 0 :=
            Finset.single_le_sum (f := fun p' => if crossBit k p'.1 p'.2 = true then J.p p' else 0)
              (fun p' _ => by split_ifs; exact J.nonneg p'; exact le_rfl) (Finset.mem_univ p)
      linarith
  -- Exact identity: `W_table J = -∑ p, if J.p p = 0 then 0 else J.p p * log(geomPred q (cellOf p))`!
  have hW_eq : W_table J =
      -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p)) := by
    unfold W_table
    have hk_eq : ∀ k : Fin 4,
        J.H (fun p => crossBit k p.1 p.2) =
        -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (predFactor q k (cellOf p)) := by
      intro k
      rw [FinDist.H, FinDist.ent_bool, binEnt_eq]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot; linarith
      change -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) = _
      have hq_def : q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0 := rfl
      have h1_def : 1 - q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0 := by
        rw [h1mq]; rfl
      have hL_rew : -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) =
          -(∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0) * Real.log (q k) -
          (∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0) * Real.log (1 - q k) :=
        congrArg₂ (· - ·) (congrArg (· * Real.log (q k)) (congrArg Neg.neg hq_def))
          (congrArg (· * Real.log (1 - q k)) h1_def)
      rw [hL_rew, neg_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        have hc : isCompat p.1 p.2 = true := by
          by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
        simp only [cellBit_cellOf hc k]
        unfold predFactor
        cases cellBit k (cellOf p) <;> simp [hJp]
    simp_rw [hk_eq, Finset.sum_neg_distrib, mul_neg]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hJp : J.p p = 0
    · simp [hJp]
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      simp only [hJp, ↓reduceIte]
      rw [log_geomPred_eq (hfac_pos p hpos), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  -- Apply `Real.log_le_sub_one_of_pos` pointwise!
  have hpt : ∀ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) ≤
      (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p := by
    intro p
    by_cases hJp : J.p p = 0
    · simp only [hJp, ↓reduceIte, sub_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (ht p.1).le (hv p.2).le) (geomPred_nonneg hq _)
      · exact le_rfl
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      have hc : isCompat p.1 p.2 = true := by
        by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
      simp only [hJp, hc, ↓reduceIte]
      have hg : 0 < geomPred q (cellOf p) :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
      have harg : 0 < t p.1 * v p.2 * geomPred q (cellOf p) / J.p p :=
        div_pos (mul_pos (mul_pos (ht p.1) (hv p.2)) hg) hpos
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hR : J.p p * (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p - 1) =
          t p.1 * v p.2 * geomPred q (cellOf p) - J.p p := by field_simp [hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hpt p
  have hRHS_eq : ∑ p : Fin 4 × Fin 4,
      ((if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p) =
      (∑ c : Fin 6, B_cell t v c * geomPred q c) - 1 := by
    rw [Finset.sum_sub_distrib, J.sum_eq_one]
    congr 1
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) =
        ∑ c : Fin 6, if isCompat p.1 p.2 = true ∧ cellOf p = c then
          t p.1 * v p.2 * geomPred q c else 0 := by
      intro p
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [hc, true_and, ↓reduceIte]
        have : ∀ c : Fin 6, (if cellOf p = c then t p.1 * v p.2 * geomPred q c else 0) =
            if c = cellOf p then t p.1 * v p.2 * geomPred q (cellOf p) else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      · simp [hc]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [B_cell_eq_sum t v c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hLHS_eq : ∑ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
      (∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2)) - W_table J + J.ent := by
    rw [hW_eq, FinDist.ent]
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
        J.p p * Real.log (t p.1 * v p.2) +
        (if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p))) +
        Real.negMulLog (J.p p) := by
      intro p
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
        have hg : 0 < geomPred q (cellOf p) :=
          Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
        simp only [hJp, ↓reduceIte]
        rw [Real.log_div (mul_pos htv hg).ne' hpos.ne', Real.log_mul htv.ne' hg.ne', Real.negMulLog]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  linarith

/-! ### Two Sufficient Tests (`shortcut` and `sixcell_witness`) -/

/-- Helper: grouped 6-cell KL bound from `log_sum_grouped`. -/
private lemma grouped_sixcell_kl {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s) (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    let P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
    (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / B_cell t v c)) ≤
      -J.ent - ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) := by
  intro P
  -- Apply `log_sum_grouped` on the subtype of compatible pairs!
  let Compat := { p : Fin 4 × Fin 4 // isCompat p.1 p.2 = true }
  have hgrp := FinDist.log_sum_grouped (α := Compat) (β := Fin 6)
    (fun x => J.p x.1) (fun x => t x.1.1 * v x.1.2) (fun x => cellOf x.1)
    (fun x => J.nonneg x.1) (fun x => mul_pos (ht x.1.1) (hv x.1.2))
  have hP_eq : ∀ c : Fin 6,
      (∑ x : Compat, if cellOf x.1 = c then J.p x.1 else 0) = P c := by
    intro c
    dsimp only [P]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
    have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
        (if cellOf x.1 = c then J.p x.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnc : isCompat x.1.1 x.1.2 = false := Bool.eq_false_iff.mpr x.2
      simp [hcompat x.1 hnc]
    rw [hzero, add_zero]
  have hB_eq : ∀ c : Fin 6,
      (∑ x : Compat, if cellOf x.1 = c then t x.1.1 * v x.1.2 else 0) = B_cell t v c := by
    intro c
    rw [B_cell_eq_sum t v c]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
    have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
        (if isCompat x.1.1 x.1.2 = true ∧ cellOf x.1 = c then t x.1.1 * v x.1.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [x.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x _ => by simp [x.2]
  have hRHS_eq : (∑ x : Compat, if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2))) =
      -J.ent - ∑ p : Fin 4 × Fin 4, J.p p * Real.log (t p.1 * v p.2) := by
    have hfull : ∑ p : Fin 4 × Fin 4, (if J.p p = 0 then 0 else J.p p * Real.log (J.p p / (t p.1 * v p.2))) =
        ∑ x : Compat, if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (p := fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true)]
      have hzero : ∑ x : { p : Fin 4 × Fin 4 // ¬ isCompat p.1 p.2 = true },
          (if J.p x.1 = 0 then 0 else J.p x.1 * Real.log (J.p x.1 / (t x.1.1 * v x.1.2))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => by simp [hcompat x.1 (Bool.eq_false_iff.mpr x.2)]
      rw [hzero, add_zero]
    rw [← hfull, FinDist.ent, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hJp : J.p p = 0
    · simp [hJp]
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      have htv : 0 < t p.1 * v p.2 := mul_pos (ht p.1) (hv p.2)
      simp only [hJp, ↓reduceIte, Real.log_div hpos.ne' htv.ne', Real.negMulLog]
      ring
  simp only [hP_eq, hB_eq, hRHS_eq] at hgrp
  exact hgrp

/-- **Test A (Shortcut)**: `B_0^4 + (B_1 + B_2 + B_3 + B_4 + B_5)^4 ≤ 1 → PredBound t v`. -/
theorem shortcut_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s)
    (hshort : B_cell t v 0 ^ 4 +
      (B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5) ^ 4 ≤ 1) :
    PredBound t v := by
  apply table_bound_imp_PredBound ht hv
  intro J hcompat
  have hW := W_table_ge_three_quarters_binEnt J hcompat
  have hkl := grouped_sixcell_kl ht hv J hcompat
  set P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
  have hP_nn : ∀ c, 0 ≤ P c := fun c =>
    Finset.sum_nonneg fun p _ => by split_ifs; exact J.nonneg p; exact le_rfl
  have hP0 : P 0 = J.p (0, 0) := by
    simp only [P, Fintype.sum_prod_type, Fin.sum_univ_four, cellOf]
    norm_num
  have hP_sum : ∑ c : Fin 6, P c = 1 := by
    simp only [P]; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, J.sum_eq_one]
  -- Group `{0}` vs `{1, 2, 3, 4, 5}` via `log_sum_grouped`!
  have hgrp2 := FinDist.log_sum_grouped (α := Fin 6) (β := Bool)
    P (B_cell t v) (fun c => decide (c ≠ 0)) hP_nn (B_cell_pos ht hv)
  have hPf : (∑ c : Fin 6, if decide (c ≠ 0) = false then P c else 0) = J.p (0, 0) := by
    simp [hP0]
  have hPt : (∑ c : Fin 6, if decide (c ≠ 0) = true then P c else 0) = 1 - J.p (0, 0) := by
    have : P 0 + (P 1 + P 2 + P 3 + P 4 + P 5) = 1 := by
      have := hP_sum; simp only [Fin.sum_univ_six] at this; linarith
    simp [Fin.sum_univ_six]; linarith
  have hBf : (∑ c : Fin 6, if decide (c ≠ 0) = false then B_cell t v c else 0) = B_cell t v 0 := by
    simp
  have hBt : (∑ c : Fin 6, if decide (c ≠ 0) = true then B_cell t v c else 0) =
      B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5 := by
    simp [Fin.sum_univ_six]
  rw [Fintype.sum_bool] at hgrp2
  simp only [hPf, hPt, hBf, hBt] at hgrp2
  set z := J.p (0, 0)
  set B0 := B_cell t v 0
  set B1 := B_cell t v 1 + B_cell t v 2 + B_cell t v 3 + B_cell t v 4 + B_cell t v 5
  have hB0 : 0 < B0 := B_cell_pos ht hv 0
  have hB1 : 0 < B1 := by
    have := B_cell_pos ht hv 1; have := B_cell_pos ht hv 2
    have := B_cell_pos ht hv 3; have := B_cell_pos ht hv 4; have := B_cell_pos ht hv 5; linarith
  have hz0 : 0 ≤ z := J.nonneg (0, 0)
  have hz1 : z ≤ 1 := J.le_one (0, 0)
  -- Show `(3/4) binEnt z + (z log(z/B0) + (1-z) log((1-z)/B1)) ≥ 0`!
  have hterm0 : (if z = 0 then 0 else z * Real.log (B0 ^ 4 / z)) ≤ B0 ^ 4 - z := by
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, sub_zero]; positivity
    · simp only [hz, ↓reduceIte]
      have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos hB0 4) hz_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hz_pos.le
      have hR : z * (B0 ^ 4 / z - 1) = B0 ^ 4 - z := by field_simp [hz_pos.ne']
      linarith
  have hterm1 : (if 1 - z = 0 then 0 else (1 - z) * Real.log (B1 ^ 4 / (1 - z))) ≤ B1 ^ 4 - (1 - z) := by
    by_cases h1z : 1 - z = 0
    · simp only [h1z, ↓reduceIte, sub_zero]; positivity
    · simp only [h1z, ↓reduceIte]
      have h1z_pos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (pow_pos hB1 4) h1z_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog h1z_pos.le
      have hR : (1 - z) * (B1 ^ 4 / (1 - z) - 1) = B1 ^ 4 - (1 - z) := by field_simp [h1z_pos.ne']
      linarith
  have hrel0 : (3 / 4 : ℝ) * Real.negMulLog z + (if z = 0 then 0 else z * Real.log (z / B0)) =
      -(1 / 4 : ℝ) * (if z = 0 then 0 else z * Real.log (B0 ^ 4 / z)) := by
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      simp only [hz, ↓reduceIte, Real.negMulLog, Real.log_div hz_pos.ne' hB0.ne',
        Real.log_div (pow_pos hB0 4).ne' hz_pos.ne', Real.log_pow]
      push_cast; ring
  have hrel1 : (3 / 4 : ℝ) * Real.negMulLog (1 - z) + (if 1 - z = 0 then 0 else (1 - z) * Real.log ((1 - z) / B1)) =
      -(1 / 4 : ℝ) * (if 1 - z = 0 then 0 else (1 - z) * Real.log (B1 ^ 4 / (1 - z))) := by
    by_cases h1z : 1 - z = 0
    · simp [h1z]
    · have h1z_pos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      simp only [h1z, ↓reduceIte, Real.negMulLog, Real.log_div h1z_pos.ne' hB1.ne',
        Real.log_div (pow_pos hB1 4).ne' h1z_pos.ne', Real.log_pow]
      push_cast; ring
  have hbe : binEnt z = Real.negMulLog z + Real.negMulLog (1 - z) := rfl
  linarith

/-- **Test B (6-cell Reference Witness)**: `∀ c, (B_cell t v c)^4 * N_cell R c ≤ (R c)^4 → PredBound t v`. -/
theorem sixcell_witness_imp_PredBound {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 < t s) (hv : ∀ s, 0 < v s)
    (R : Fin 6 → ℕ) (hR : ∀ c, 0 < R c)
    (hwit : ∀ c : Fin 6, B_cell t v c ^ 4 * (N_cell R c : ℝ) ≤ (R c : ℝ) ^ 4) :
    PredBound t v := by
  apply table_bound_imp_PredBound ht hv
  intro J hcompat
  have hkl := grouped_sixcell_kl ht hv J hcompat
  set P : Fin 6 → ℝ := fun c => ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0
  have hP_nn : ∀ c, 0 ≤ P c := fun c =>
    Finset.sum_nonneg fun p _ => by split_ifs; exact J.nonneg p; exact le_rfl
  set nR : ℕ := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  have hnR_pos : (0 : ℝ) < (nR : ℝ) := by
    have : 0 < nR := by have := hR 0; omega
    exact Nat.cast_pos.mpr this
  let ρ : Fin 6 → ℝ := fun c => (R c : ℝ) / (nR : ℝ)
  have hρ_pos : ∀ c, 0 < ρ c := fun c => div_pos (Nat.cast_pos.mpr (hR c)) hnR_pos
  have hρ_sum : ∑ c : Fin 6, ρ c = 1 := by
    simp only [ρ, ← Finset.sum_div, Fin.sum_univ_six]
    have hnum : (R 0 : ℝ) + (R 1 : ℝ) + (R 2 : ℝ) + (R 3 : ℝ) + (R 4 : ℝ) + (R 5 : ℝ) = (nR : ℝ) := by
      simp only [nR]; push_cast; ring
    rw [hnum, div_self hnR_pos.ne']
  -- Induced binary marginals `q_k` of `ρ`!
  let q : Fin 4 → ℝ := fun k => ∑ c : Fin 6, if cellBit k c = false then ρ c else 0
  have hq_vals :
      q 0 = ((R 0 + R 1 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 1 = ((R 0 + R 2 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 2 = ((R 0 + R 3 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 3 = ((R 0 + R 4 : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [q, Fin.sum_univ_six, cellBit, ρ]; ring
  have h1mq_vals :
      1 - q 0 = ((nR - (R 0 + R 1) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 1 = ((nR - (R 0 + R 2) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 2 = ((nR - (R 0 + R 3) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 3 = ((nR - (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq_vals.1, Nat.cast_sub (by omega : R 0 + R 1 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.1, Nat.cast_sub (by omega : R 0 + R 2 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.1, Nat.cast_sub (by omega : R 0 + R 3 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.2, Nat.cast_sub (by omega : R 0 + R 4 ≤ nR)]; field_simp [hnR_pos.ne']
  have hq_bounds : ∀ k : Fin 4, 0 < q k ∧ q k < 1 := by
    intro k
    have h0 := hR 0; have h1 := hR 1; have h2 := hR 2
    have h3 := hR 3; have h4 := hR 4; have h5 := hR 5
    fin_cases k
    · change 0 < q 0 ∧ q 0 < 1
      rw [hq_vals.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 1 < nR)
    · change 0 < q 1 ∧ q 1 < 1
      rw [hq_vals.2.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 2 < nR)
    · change 0 < q 2 ∧ q 2 < 1
      rw [hq_vals.2.2.1]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 3 < nR)
    · change 0 < q 3 ∧ q 3 < 1
      rw [hq_vals.2.2.2]; constructor
      · positivity
      · rw [div_lt_one hnR_pos]; exact_mod_cast (by omega : R 0 + R 4 < nR)
  -- Exact identity: `(geomPred q c)^4 = (N_cell R c : ℝ) / (nR : ℝ)^4`!
  have hgeom4 : ∀ c : Fin 6, geomPred q c ^ 4 = (N_cell R c : ℝ) / (nR : ℝ) ^ 4 := by
    intro c
    rw [geomPred_pow_four (fun k => ⟨(hq_bounds k).1.le, (hq_bounds k).2.le⟩), Fin.prod_univ_four]
    fin_cases c <;> dsimp only
    · change predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 = (N_cell R 0 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 =
          q 0 * q 1 * q 2 * q 3 := by simp [predFactor, cellBit]
      rw [hpf, hq_vals.1, hq_vals.2.1, hq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((R 0 + R 1) * (R 0 + R 2) * (R 0 + R 3) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 = (N_cell R 1 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 =
          q 0 * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.1]
      change _ = (((R 0 + R 1) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 = (N_cell R 2 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 =
          (1 - q 0) * q 1 * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.2.1]
      change _ = (((nR - (R 0 + R 1)) * (R 0 + R 2) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 = (N_cell R 3 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 =
          (1 - q 0) * (1 - q 1) * q 2 * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.2, hq_vals.2.2.1]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (R 0 + R 3) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 = (N_cell R 4 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * q 3 := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 = (N_cell R 5 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
  -- Hence `B_cell t v c * geomPred q c ≤ ρ c` for all `c : Fin 6`!
  have hBg_le_ρ : ∀ c : Fin 6, B_cell t v c * geomPred q c ≤ ρ c := by
    intro c
    have hpow : (B_cell t v c * geomPred q c) ^ 4 ≤ (ρ c) ^ 4 := by
      rw [mul_pow, hgeom4 c]
      simp only [ρ, div_pow]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hwit c) (by positivity)
    have hL_nn : 0 ≤ B_cell t v c * geomPred q c :=
      mul_nonneg (B_cell_pos ht hv c).le (geomPred_pos hq_bounds c).le
    have hR_nn : 0 ≤ ρ c := (hρ_pos c).le
    by_contra hgt
    have hlt : ρ c < B_cell t v c * geomPred q c := lt_of_not_ge hgt
    have : (ρ c) ^ 4 < (B_cell t v c * geomPred q c) ^ 4 := pow_lt_pow_left₀ hlt hR_nn (by norm_num)
    linarith
  -- Data processing: for each `k : Fin 4`, `H(P_k) ≥ H(P_k, ρ_k) - D(P || ρ)`!
  have hdp : ∀ k : Fin 4,
      (-∑ c : Fin 6, P c * Real.log (predFactor q k c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) ≤
      J.H (fun p => crossBit k p.1 p.2) := by
    intro k
    have hgrp := FinDist.log_sum_grouped (α := Fin 6) (β := Bool)
      P ρ (cellBit k) hP_nn hρ_pos
    have hPk_f : (∑ c : Fin 6, if cellBit k c = false then P c else 0) =
        (J.map (fun p => crossBit k p.1 p.2)).p false := by
      simp only [P, FinDist.map]
      have hpush : ∀ c : Fin 6, (if cellBit k c = false then ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0 else 0) =
          ∑ p : Fin 4 × Fin 4, if cellBit k c = false then (if cellOf p = c then J.p p else 0) else 0 := by
        intro c; split_ifs <;> simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcoll : ∑ c : Fin 6, (if cellBit k c = false then if cellOf p = c then J.p p else 0 else 0) =
          if cellBit k (cellOf p) = false then J.p p else 0 := by
        have : ∀ c : Fin 6, (if cellBit k c = false then if cellOf p = c then J.p p else 0 else 0) =
            if c = cellOf p then if cellBit k (cellOf p) = false then J.p p else 0 else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      rw [hcoll]
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
      · simp [hcompat p (Bool.eq_false_iff.mpr hc)]
    have hPk_t : (∑ c : Fin 6, if cellBit k c = true then P c else 0) =
        (J.map (fun p => crossBit k p.1 p.2)).p true := by
      simp only [P, FinDist.map]
      have hpush : ∀ c : Fin 6, (if cellBit k c = true then ∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0 else 0) =
          ∑ p : Fin 4 × Fin 4, if cellBit k c = true then (if cellOf p = c then J.p p else 0) else 0 := by
        intro c; split_ifs <;> simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcoll : ∑ c : Fin 6, (if cellBit k c = true then if cellOf p = c then J.p p else 0 else 0) =
          if cellBit k (cellOf p) = true then J.p p else 0 := by
        have : ∀ c : Fin 6, (if cellBit k c = true then if cellOf p = c then J.p p else 0 else 0) =
            if c = cellOf p then if cellBit k (cellOf p) = true then J.p p else 0 else 0 := by
          intro c
          by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      rw [hcoll]
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [cellBit_cellOf hc k]
      · simp [hcompat p (Bool.eq_false_iff.mpr hc)]
    have hρk_f : (∑ c : Fin 6, if cellBit k c = false then ρ c else 0) = q k := rfl
    have hρk_t : (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = 1 - q k := by
      have : (∑ c : Fin 6, if cellBit k c = false then ρ c else 0) +
             (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = ∑ c : Fin 6, ρ c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by cases cellBit k c <;> simp
      linarith [hρ_sum]
    rw [Fintype.sum_bool] at hgrp
    simp only [hPk_f, hPk_t, hρk_f, hρk_t] at hgrp
    set pf := (J.map (fun p => crossBit k p.1 p.2)).p false
    set pt := (J.map (fun p => crossBit k p.1 p.2)).p true
    have hpf_nn : 0 ≤ pf := (J.map _).nonneg false
    have hpt_nn : 0 ≤ pt := (J.map _).nonneg true
    have hcross : ∑ c : Fin 6, P c * Real.log (predFactor q k c) =
        pf * Real.log (q k) + pt * Real.log (1 - q k) := by
      rw [← hPk_f, ← hPk_t, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by
        unfold predFactor; cases cellBit k c <;> simp
    have hpf_id : (if pf = 0 then 0 else pf * Real.log (pf / q k)) =
        -Real.negMulLog pf - pf * Real.log (q k) := by
      by_cases h0 : pf = 0
      · simp [h0]
      · have hpos : 0 < pf := lt_of_le_of_ne hpf_nn (Ne.symm h0)
        simp only [h0, ↓reduceIte, Real.log_div hpos.ne' (hq_bounds k).1.ne', Real.negMulLog]; ring
    have hpt_id : (if pt = 0 then 0 else pt * Real.log (pt / (1 - q k))) =
        -Real.negMulLog pt - pt * Real.log (1 - q k) := by
      by_cases h0 : pt = 0
      · simp [h0]
      · have hpos : 0 < pt := lt_of_le_of_ne hpt_nn (Ne.symm h0)
        have h1q : 0 < 1 - q k := by linarith [(hq_bounds k).2]
        simp only [h0, ↓reduceIte, Real.log_div hpos.ne' h1q.ne', Real.negMulLog]; ring
    have hH : J.H (fun p => crossBit k p.1 p.2) = Real.negMulLog pf + Real.negMulLog pt := by
      unfold FinDist.H FinDist.ent
      rw [Fintype.sum_bool, add_comm]
    rw [hcross, hH]
    rw [hpf_id, hpt_id] at hgrp
    linarith
  -- Average `hdp` over `k : Fin 4` and cancel `P_c log P_c` with `hkl`!
  have hW_ge : (-∑ c : Fin 6, P c * Real.log (geomPred q c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) ≤ W_table J := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hdp k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat] at hsum
    have hgeom_sum : ∑ k : Fin 4, (-∑ c : Fin 6, P c * Real.log (predFactor q k c)) =
        4 * (-∑ c : Fin 6, P c * Real.log (geomPred q c)) := by
      rw [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [log_geomPred_eq (fun k => predFactor_pos hq_bounds k c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    unfold W_table
    linarith
  have hcancel : 0 ≤ (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / B_cell t v c)) -
      (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) -
      ∑ c : Fin 6, P c * Real.log (geomPred q c) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun c _ => ?_
    by_cases hPc : P c = 0
    · simp [hPc]
    · have hpos : 0 < P c := lt_of_le_of_ne (hP_nn c) (Ne.symm hPc)
      have hB : 0 < B_cell t v c := B_cell_pos ht hv c
      have hρ : 0 < ρ c := hρ_pos c
      have hg : 0 < geomPred q c := geomPred_pos hq_bounds c
      simp only [hPc, ↓reduceIte]
      have hrew : P c * Real.log (P c / B_cell t v c) - P c * Real.log (P c / ρ c) -
          P c * Real.log (geomPred q c) =
          P c * Real.log (ρ c / (B_cell t v c * geomPred q c)) := by
        rw [Real.log_div hpos.ne' hB.ne', Real.log_div hpos.ne' hρ.ne',
            Real.log_div hρ.ne' (mul_pos hB hg).ne', Real.log_mul hB.ne' hg.ne']
        ring
      rw [hrew]
      exact mul_nonneg hpos.le (Real.log_nonneg ((one_le_div (mul_pos hB hg)).mpr (hBg_le_ρ c)))
  linarith

/-! ### Symmetries and Bilinear Convex Combinations of `PredBound` -/

lemma PredBound.symm {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound v t := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 0 | 1 => r 2 | 2 => r 1 | _ => r 3
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell v t c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg1 : geomPred r 1 = geomPred r' 1 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg2 : geomPred r 2 = geomPred r' 3 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg3 : geomPred r 3 = geomPred r' 2 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg4 : geomPred r 4 = geomPred r' 4 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    simp [Fin.sum_univ_six, B_cell, hg0, hg1, hg2, hg3, hg4, hg5]
    ring
  linarith

lemma PredBound.swapLeft {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound (swapMid t) v := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 2 | 1 => r 3 | 2 => r 0 | _ => r 1
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell (swapMid t) v c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg1 : geomPred r 1 = geomPred r' 3 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg2 : geomPred r 2 = geomPred r' 4 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg3 : geomPred r 3 = geomPred r' 1 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg4 : geomPred r 4 = geomPred r' 2 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    simp [Fin.sum_univ_six, B_cell, swapMid, hg0, hg1, hg2, hg3, hg4, hg5]
    ring
  linarith

lemma PredBound.swapRight {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound t (swapMid v) :=
  (h.symm.swapLeft).symm

/-- Bilinear convex combinations preserve `PredBound`. -/
theorem PredBound_convex_combo {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → Fin 4 → ℝ) (w : κ → Fin 4 → ℝ)
    (α : ι → ℝ) (β : κ → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∑ j, β j = 1)
    (hpair : ∀ i j, PredBound (u i) (w j)) :
    PredBound (fun s => ∑ i, α i * u i s) (fun s => ∑ j, β j * w j s) := by
  intro r hr
  have hbilin : ∀ c : Fin 6,
      B_cell (fun s => ∑ i, α i * u i s) (fun s => ∑ j, β j * w j s) c =
      ∑ i, ∑ j, α i * β j * B_cell (u i) (w j) c := by
    intro c
    have hprod : ∀ a b : Fin 4,
        (∑ i, α i * u i a) * (∑ j, β j * w j b) =
        ∑ i, ∑ j, α i * β j * (u i a * w j b) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    fin_cases c
    · simp only [B_cell]; exact hprod 0 0
    · simp only [B_cell]; exact hprod 1 1
    · simp only [B_cell]; exact hprod 1 2
    · simp only [B_cell]; exact hprod 2 1
    · simp only [B_cell]; exact hprod 2 2
    · simp only [B_cell]
      have h1 := hprod 3 1; have h2 := hprod 3 2; have h3 := hprod 3 3
      have h4 := hprod 1 3; have h5 := hprod 2 3
      have hexp : (∑ i, α i * u i 3) * ((∑ j, β j * w j 1) + (∑ j, β j * w j 2) + (∑ j, β j * w j 3)) +
          ((∑ i, α i * u i 1) + (∑ i, α i * u i 2)) * (∑ j, β j * w j 3) =
          (∑ i, α i * u i 3) * (∑ j, β j * w j 1) + (∑ i, α i * u i 3) * (∑ j, β j * w j 2) +
          (∑ i, α i * u i 3) * (∑ j, β j * w j 3) + (∑ i, α i * u i 1) * (∑ j, β j * w j 3) +
          (∑ i, α i * u i 2) * (∑ j, β j * w j 3) := by ring
      rw [hexp, h1, h2, h3, h4, h5]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hbilin, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ i, ∑ c : Fin 6, ∑ j, α i * β j * B_cell (u i) (w j) c * geomPred r c) =
      ∑ i, ∑ j, α i * β j * (∑ c : Fin 6, B_cell (u i) (w j) c * geomPred r c) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hswap]
  calc ∑ i, ∑ j, α i * β j * (∑ c : Fin 6, B_cell (u i) (w j) c * geomPred r c)
      ≤ ∑ i, ∑ j, α i * β j * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hpair i j r hr) (mul_nonneg (hα0 i) (hβ0 j))
    _ = 1 := by
        simp_rw [mul_one, ← Finset.mul_sum, hβ1, mul_one, hα1]

end C6
