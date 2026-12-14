/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6.LowEntropy

/-!
# Barycentric Private-Label Refinement (`C6.Refinement`)

Constructs the single-site barycentric private-label channel on a monotone grid
`0 = nodes 0 < ... < nodes (K - 1) = 1` with tangent chord-error bounds `err`,
lifts `resampDist μ` to four conditionally independent labels `(T₁, T₂, T₃, T₄)`,
and proves the master sitewise reduction `refinement_site_bound`.
-/

@[expose] public section

open scoped BigOperators

namespace C6

/-- Single-return 4-state probabilities `(x y, x (1 - y), (1 - x) y, (1 - x) (1 - y))`. -/
def stateProb (x y : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => x * y
  | ⟨1, _⟩ => x * (1 - y)
  | ⟨2, _⟩ => (1 - x) * y
  | ⟨3, _⟩ => (1 - x) * (1 - y)

lemma stateProb_pairState (x y : ℝ) (a b : Bool) :
    stateProb x y (pairState a b) = (if a then 1 - x else x) * (if b then 1 - y else y) := by
  cases a <;> cases b <;> rfl

/-- Cross-entropy tangent majorizes binary entropy: `binEnt p ≤ -p log t - (1 - p) log (1 - t)`. -/
lemma binEnt_le_tangent {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    binEnt p ≤ -p * Real.log t - (1 - p) * Real.log (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith
  by_cases hpz : p = 0
  · subst hpz
    simp only [binEnt_zero, neg_zero, zero_mul, sub_zero, zero_sub, one_mul]
    have hlog : Real.log (1 - t) < 0 := Real.log_neg h1mt (by linarith)
    linarith
  · by_cases hpone : p = 1
    · subst hpone
      simp only [binEnt_one, sub_self, zero_mul, sub_zero, neg_mul, one_mul]
      have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have h1mp_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro h; exact hpone (by linarith))
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hp_pos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos h1mt h1mp_pos)
      have hm1 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 h1mp_pos.le
      rw [Real.log_div ht0.ne' hp_pos.ne'] at hm1
      rw [Real.log_div h1mt.ne' h1mp_pos.ne'] at hm2
      have hr1 : p * (t / p - 1) = t - p := by field_simp [hp_pos.ne']
      have hr2 : (1 - p) * ((1 - t) / (1 - p) - 1) = (1 - t) - (1 - p) := by
        field_simp [h1mp_pos.ne']
      rw [binEnt_eq]
      linarith

/-- A monotone grid on `[0, 1]` with tangent chord-error bounds at each node. -/
structure GridSpec (K : ℕ) where
  hK : 2 ≤ K
  nodes : Fin K → ℝ
  err : Fin K → ℝ
  h0 : nodes ⟨0, by omega⟩ = 0
  h1 : nodes ⟨K - 1, by omega⟩ = 1
  hmono : ∀ j : ℕ, (hj : j + 1 < K) → nodes ⟨j, by omega⟩ < nodes ⟨j + 1, hj⟩
  herr_nn : ∀ k : Fin K, 0 ≤ err k
  herr_gap : ∀ j : ℕ, (hj : j + 1 < K) →
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (-nodes ⟨j, by omega⟩ * Real.log t - (1 - nodes ⟨j, by omega⟩) * Real.log (1 - t)) -
        binEnt (nodes ⟨j, by omega⟩) ≤ err ⟨j, by omega⟩ ∧
      (-nodes ⟨j + 1, hj⟩ * Real.log t - (1 - nodes ⟨j + 1, hj⟩) * Real.log (1 - t)) -
        binEnt (nodes ⟨j + 1, hj⟩) ≤ err ⟨j + 1, hj⟩

namespace GridSpec

variable {K : ℕ} (G : GridSpec K)

lemma nodes_le_of_le {a b : Fin K} (hab : a.val ≤ b.val) : G.nodes a ≤ G.nodes b := by
  have haux : ∀ d : ℕ, ∀ j : ℕ, (hj : j + d < K) →
      G.nodes ⟨j, by omega⟩ ≤ G.nodes ⟨j + d, hj⟩ := by
    intro d
    induction d with
    | zero => intro j hj; exact le_rfl
    | succ d ih =>
        intro j hj
        have hstep := (G.hmono (j + d) (by omega)).le
        have hprev := ih j (by omega)
        exact hprev.trans hstep
  have := haux (b.val - a.val) a.val (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin K) = b := Fin.ext (by dsimp; omega)
  have ha : (⟨a.val, by omega⟩ : Fin K) = a := Fin.ext rfl
  rwa [ha, hb] at this

lemma nodes_nonneg (k : Fin K) : 0 ≤ G.nodes k := by
  rw [← G.h0]
  exact G.nodes_le_of_le (Nat.zero_le _)

lemma nodes_le_one (k : Fin K) : G.nodes k ≤ 1 := by
  rw [← G.h1]
  have hle : k.val ≤ (⟨K - 1, by have := G.hK; omega⟩ : Fin K).val := by
    dsimp; have := k.isLt; omega
  exact G.nodes_le_of_le hle

lemma exists_bracket {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ j : ℕ, ∃ hj : j + 1 < K, G.nodes ⟨j, by omega⟩ ≤ p ∧ p ≤ G.nodes ⟨j + 1, hj⟩ := by
  have haux : ∀ m : ℕ, (hm : m < K) → 0 < m → p ≤ G.nodes ⟨m, hm⟩ →
      ∃ j : ℕ, ∃ hj : j + 1 < K, G.nodes ⟨j, by omega⟩ ≤ p ∧ p ≤ G.nodes ⟨j + 1, hj⟩ := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
        intro hm _ hpm
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨0, hm, by rw [G.h0]; exact hp0, hpm⟩
        · by_cases hle : p ≤ G.nodes ⟨m, by omega⟩
          · exact ih (by omega) (by omega) hle
          · exact ⟨m, hm, le_of_not_ge hle, hpm⟩
  exact haux (K - 1) (by have := G.hK; omega) (by have := G.hK; omega) (by rw [G.h1]; exact hp1)

lemma exists_baryWeights {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ π : Fin K → ℝ,
      (∀ k, 0 ≤ π k) ∧
      (∑ k, π k = 1) ∧
      (∑ k, π k * G.nodes k = p) ∧
      (0 ≤ binEnt p - ∑ k, π k * binEnt (G.nodes k)) ∧
      (binEnt p - ∑ k, π k * binEnt (G.nodes k) ≤ ∑ k, π k * G.err k) := by
  rcases G.exists_bracket hp0 hp1 with ⟨j, hj, hlo, hhi⟩
  let jl : Fin K := ⟨j, by omega⟩
  let jr : Fin K := ⟨j + 1, hj⟩
  have hne : jl ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
  have hlt : G.nodes jl < G.nodes jr := G.hmono j hj
  have hden : 0 < G.nodes jr - G.nodes jl := by linarith
  let α : ℝ := (G.nodes jr - p) / (G.nodes jr - G.nodes jl)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
  let π : Fin K → ℝ := fun k => if k = jl then α else if k = jr then 1 - α else 0
  have hsum_f : ∀ f : Fin K → ℝ, ∑ k : Fin K, π k * f k = α * f jl + (1 - α) * f jr := by
    intro f
    have hsplit : ∀ k : Fin K, π k * f k =
        (if k = jl then α * f jl else 0) + (if k = jr then (1 - α) * f jr else 0) := by
      intro k
      dsimp only [π]
      by_cases h1 : k = jl
      · subst h1; simp [hne]
      · by_cases h2 : k = jr
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum1 : ∑ k : Fin K, π k = 1 := by
    have := hsum_f (fun _ => 1)
    simp only [mul_one] at this
    linarith
  have hmean : ∑ k : Fin K, π k * G.nodes k = p := by
    rw [hsum_f]
    simp only [α]
    field_simp [hden.ne']; ring
  have hconc : ∑ k : Fin K, π k * binEnt (G.nodes k) ≤ binEnt p := by
    rw [hsum_f]
    have hc := binEnt_concaveOn.2 ⟨G.nodes_nonneg jl, G.nodes_le_one jl⟩
      ⟨G.nodes_nonneg jr, G.nodes_le_one jr⟩ hα0 (show 0 ≤ 1 - α by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    have harg : α * G.nodes jl + (1 - α) * G.nodes jr = p := by
      rw [← hsum_f]; exact hmean
    rwa [harg] at hc
  rcases G.herr_gap j hj with ⟨t, ⟨ht0, ht1⟩, hgapl, hgapr⟩
  have hupper : binEnt p - ∑ k : Fin K, π k * binEnt (G.nodes k) ≤ ∑ k : Fin K, π k * G.err k := by
    rw [hsum_f (fun k => binEnt (G.nodes k)), hsum_f G.err]
    have htan := binEnt_le_tangent hp0 hp1 ht0 ht1
    have harg : α * G.nodes jl + (1 - α) * G.nodes jr = p := by
      rw [← hsum_f]; exact hmean
    have haff : -p * Real.log t - (1 - p) * Real.log (1 - t) =
        α * (-G.nodes jl * Real.log t - (1 - G.nodes jl) * Real.log (1 - t)) +
        (1 - α) * (-G.nodes jr * Real.log t - (1 - G.nodes jr) * Real.log (1 - t)) := by
      rw [← harg]; ring
    have hl := mul_le_mul_of_nonneg_left hgapl hα0
    have hr := mul_le_mul_of_nonneg_left hgapr (by linarith : 0 ≤ 1 - α)
    linarith
  refine ⟨π, ?_, hsum1, hmean, by linarith, hupper⟩
  intro k; dsimp only [π]; split_ifs <;> linarith

/-- Barycentric weights `π(p) : Fin K → ℝ` chosen for `p ∈ [0, 1]`. -/
noncomputable def baryW (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Fin K → ℝ :=
  Classical.choose (G.exists_baryWeights hp0 hp1)

lemma baryW_spec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ k, 0 ≤ G.baryW p hp0 hp1 k) ∧
    (∑ k, G.baryW p hp0 hp1 k = 1) ∧
    (∑ k, G.baryW p hp0 hp1 k * G.nodes k = p) ∧
    (0 ≤ binEnt p - ∑ k, G.baryW p hp0 hp1 k * binEnt (G.nodes k)) ∧
    (binEnt p - ∑ k, G.baryW p hp0 hp1 k * binEnt (G.nodes k) ≤
      ∑ k, G.baryW p hp0 hp1 k * G.err k) :=
  Classical.choose_spec (G.exists_baryWeights hp0 hp1)

end GridSpec

/-! ### Private-Label Channel & Lifted Distribution at a Single Site -/

section SingleSite

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

/-- Barycentric weights at own-arm past `u : Word n`. -/
noncomputable abbrev pastBary (u : Word n) : Fin K → ℝ :=
  G.baryW (omitForecast μ i u) (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)

/-- Private-label channel kernel `P(T = k | X_{<i} = u, X_i = b)`. -/
noncomputable def labelKer (u : Word n) (b : Bool) (k : Fin K) : ℝ :=
  let π := pastBary G μ i u
  let q := omitForecast μ i u
  match b with
  | false => if 0 < q then π k * G.nodes k / q else π k
  | true  => if q < 1 then π k * (1 - G.nodes k) / (1 - q) else π k

lemma labelKer_nonneg (u : Word n) (b : Bool) (k : Fin K) :
    0 ≤ labelKer G μ i u b k := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  cases b
  · simp only [labelKer]
    split_ifs with hq
    · exact div_nonneg (mul_nonneg (hspec.1 k) (G.nodes_nonneg k)) hq.le
    · exact hspec.1 k
  · simp only [labelKer]
    split_ifs with hq
    · exact div_nonneg (mul_nonneg (hspec.1 k) (by linarith [G.nodes_le_one k])) (by linarith)
    · exact hspec.1 k

lemma labelKer_sum_one (u : Word n) (b : Bool) :
    ∑ k : Fin K, labelKer G μ i u b k = 1 := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  cases b
  · simp only [labelKer]
    split_ifs with hq
    · rw [← Finset.sum_div]
      change (∑ k : Fin K, pastBary G μ i u k * G.nodes k) / omitForecast μ i u = 1
      rw [hspec.2.2.1, div_self hq.ne']
    · exact hspec.2.1
  · simp only [labelKer]
    split_ifs with hq
    · rw [← Finset.sum_div]
      have h1m : ∑ k : Fin K, pastBary G μ i u k * (1 - G.nodes k) = 1 - omitForecast μ i u := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hspec.2.1, hspec.2.2.1]
      rw [h1m, div_self (by linarith)]
    · exact hspec.2.1

/-- Fundamental Bayes identity for `labelKer` (valid for ALL `u, b, k`, including null/boundary). -/
lemma bayes_joint_eq (u : Word n) (b : Bool) (k : Fin K) :
    (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) * labelKer G μ i u b k =
      (pastDist μ i).p u * pastBary G μ i u k * (if b then 1 - G.nodes k else G.nodes k) := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  by_cases hu : 0 < (pastDist μ i).p u
  · have hsum_b : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, u) +
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (true, u) = (pastDist μ i).p u := by
      simp only [FinDist.map, pastDist, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxi : x i = false
      · simp [hxi]
      · have hxt : x i = true := Bool.eq_true_of_not_eq_false hxi
        simp [hxt]
    have hpf : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, u) =
        (pastDist μ i).p u * omitForecast μ i u := by
      unfold omitForecast
      split_ifs
      simp only [FinDist.condDist, pastDist]
      exact (mul_div_cancel₀ _ hu.ne').symm
    have hpt : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (true, u) =
        (pastDist μ i).p u * (1 - omitForecast μ i u) := by linarith
    cases b
    · rw [hpf]
      simp only [labelKer, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hq
      · field_simp [hq.ne']
      · have hq0 : omitForecast μ i u = 0 :=
          le_antisymm (le_of_not_gt hq) (omitForecast_nonneg μ i u)
        rw [hq0, mul_zero, zero_mul]
        have hzero : pastBary G μ i u k * G.nodes k = 0 := by
          have hsum0 : ∑ k' : Fin K, pastBary G μ i u k' * G.nodes k' = 0 := by
            rw [hspec.2.2.1, hq0]
          have hle : pastBary G μ i u k * G.nodes k ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum
              (fun k' _ => mul_nonneg (hspec.1 k') (G.nodes_nonneg k')) (Finset.mem_univ k)
          linarith [mul_nonneg (hspec.1 k) (G.nodes_nonneg k)]
        rw [mul_assoc, hzero, mul_zero]
    · rw [hpt]
      simp only [labelKer, ↓reduceIte]
      split_ifs with hq
      · have h1q : 1 - omitForecast μ i u ≠ 0 := by linarith
        field_simp [h1q]
      · have hq1 : omitForecast μ i u = 1 :=
          le_antisymm (omitForecast_le_one μ i u) (le_of_not_gt hq)
        rw [hq1, sub_self, mul_zero, zero_mul]
        have hzero : pastBary G μ i u k * (1 - G.nodes k) = 0 := by
          have hsum0 : ∑ k' : Fin K, pastBary G μ i u k' * (1 - G.nodes k') = 0 := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
            rw [hspec.2.1, hspec.2.2.1, hq1, sub_self]
          have hle : pastBary G μ i u k * (1 - G.nodes k) ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum (f := fun k' => pastBary G μ i u k' * (1 - G.nodes k'))
              (fun k' _ => mul_nonneg (hspec.1 k') (by linarith [G.nodes_le_one k']))
              (Finset.mem_univ k)
          have hnn : 0 ≤ pastBary G μ i u k * (1 - G.nodes k) :=
            mul_nonneg (hspec.1 k) (by linarith [G.nodes_le_one k])
          linarith
        rw [mul_assoc, hzero, mul_zero]
  · have hu0 : (pastDist μ i).p u = 0 := le_antisymm (le_of_not_gt hu) ((pastDist μ i).nonneg u)
    have hbu0 : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) = 0 := by
      have hle : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) ≤ (pastDist μ i).p u := by
        simp only [FinDist.map, pastDist]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Prod.mk.inj h1).2 h2
        · exact μ.nonneg x
        · exact le_rfl
      linarith [(μ.map (fun x => (x i, FinDist.prefMask i.val x))).nonneg (b, u)]
    rw [hbu0, hu0, zero_mul, zero_mul, zero_mul]

/-- Single-arm lifted distribution of `(X_i, X_{<i}, T)`. -/
noncomputable def armLabelDist : FinDist (Bool × Word n × Fin K) where
  p x := (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (x.1, x.2.1) *
    labelKer G μ i x.2.1 x.1 x.2.2
  nonneg x := mul_nonneg ((μ.map _).nonneg _) (labelKer_nonneg G μ i _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, labelKer_sum_one, mul_one]
    rw [← Fintype.sum_prod_type]
    exact (μ.map _).sum_eq_one

/-- Marginal label distribution `λ_T` on `Fin K`. -/
noncomputable def labelPrior : FinDist (Fin K) :=
  (armLabelDist G μ i).map (fun x => x.2.2)

lemma labelPrior_p (k : Fin K) :
    (labelPrior G μ i).p k = ∑ u : Word n, (pastDist μ i).p u * pastBary G μ i u k := by
  change ∑ x : Bool × Word n × Fin K,
      (if x.2.2 = k then (armLabelDist G μ i).p x else 0) = _
  simp only [armLabelDist, Fintype.sum_prod_type]
  have h1 : ∀ b : Bool, ∀ u : Word n,
      (∑ k' : Fin K, if k' = k then
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k'
      else 0) =
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k := by
    intro b u; simp
  simp_rw [h1, bayes_joint_eq, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by simp; ring

lemma labelPrior_mean :
    ∑ k : Fin K, (labelPrior G μ i).p k * G.nodes k = (μ.map (fun x => x i)).p false := by
  simp_rw [labelPrior_p, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Word n,
      ∑ k : Fin K, (pastDist μ i).p u * pastBary G μ i u k * G.nodes k =
      (pastDist μ i).p u * omitForecast μ i u := by
    intro u
    have hmul : ∀ k : Fin K, (pastDist μ i).p u * pastBary G μ i u k * G.nodes k =
        (pastDist μ i).p u * (pastBary G μ i u k * G.nodes k) := fun k => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [(G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.1]
  simp_rw [hinner]
  exact mean_omitForecast μ i

lemma labelPrior_ent_gap :
    let e' := ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)
    0 ≤ e_site μ i - e' ∧ e_site μ i - e' ≤ ∑ k : Fin K, (labelPrior G μ i).p k * G.err k := by
  dsimp only
  rw [e_site_eq_sum_binEnt]
  have he' : ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) =
      ∑ u : Word n, (pastDist μ i).p u * ∑ k : Fin K, pastBary G μ i u k * binEnt (G.nodes k) := by
    simp_rw [labelPrior_p, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have herr : ∑ k : Fin K, (labelPrior G μ i).p k * G.err k =
      ∑ u : Word n, (pastDist μ i).p u * ∑ k : Fin K, pastBary G μ i u k * G.err k := by
    simp_rw [labelPrior_p, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [he', herr, ← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun u _ => ?_
    rw [← mul_sub]
    exact mul_nonneg ((pastDist μ i).nonneg u)
      (G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.2.1
  · refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.2.2
      ((pastDist μ i).nonneg u)

lemma armLabelDist_Hcond_bit_given_past_label :
    (armLabelDist G μ i).Hcond (fun x => x.1) (fun x => x.2) =
      ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) := by
  rw [FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  have hmarg : ∀ u : Word n, ∀ k : Fin K,
      ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) =
        (pastDist μ i).p u * pastBary G μ i u k := by
    intro u k
    change ∑ x : Bool × Word n × Fin K, (if x.2 = (u, k) then (armLabelDist G μ i).p x else 0) = _
    simp only [armLabelDist, Fintype.sum_prod_type]
    have h1 : ∀ b : Bool, ∀ u' : Word n,
        (∑ k' : Fin K, if (u', k') = (u, k) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k'
        else 0) =
        if u' = u then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
        else 0 := by
      intro b u'
      by_cases hu : u' = u
      · subst hu; simp
      · simp [hu]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bayes_joint_eq, Fintype.sum_bool]
    simp; ring
  have hjoint_false : ∀ u : Word n, ∀ k : Fin K,
      ((armLabelDist G μ i).map (fun x => (x.1, x.2))).p (false, (u, k)) =
        (pastDist μ i).p u * pastBary G μ i u k * G.nodes k := by
    intro u k
    have hm : (armLabelDist G μ i).map (fun x => (x.1, x.2)) = armLabelDist G μ i :=
      FinDist.map_id _
    rw [hm]
    simpa [armLabelDist] using bayes_joint_eq G μ i u false k
  have hterm : ∀ u : Word n, ∀ k : Fin K,
      (if h : 0 < ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) then
        ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) *
          (FinDist.condDist (armLabelDist G μ i) (fun x => x.1) (fun x => x.2) (u, k) h).ent
      else 0) =
      (pastDist μ i).p u * pastBary G μ i u k * binEnt (G.nodes k) := by
    intro u k
    by_cases h : 0 < ((armLabelDist G μ i).map (fun x => x.2)).p (u, k)
    · simp only [h, ↓reduceDIte, FinDist.ent_bool]
      refine congrArg₂ (· * ·) (hmarg u k) (congrArg binEnt ?_)
      simp only [FinDist.condDist, hjoint_false u k, hmarg u k]
      have hp_pos : 0 < (pastDist μ i).p u * pastBary G μ i u k := by rwa [← hmarg u k]
      exact mul_div_cancel_left₀ (G.nodes k) hp_pos.ne'
    · simp only [h, ↓reduceDIte]
      have h0 : (pastDist μ i).p u * pastBary G μ i u k = 0 := by
        rw [← hmarg u k]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [labelPrior_p, Finset.sum_mul]

lemma armLabelDist_mutual_info :
    (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) -
    (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) =
      e_site μ i - ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) := by
  have hm_bu : (armLabelDist G μ i).map (fun x => (x.1, x.2.1)) =
      μ.map (fun w => (w i, FinDist.prefMask i.val w)) := by
    ext ⟨b, u⟩
    change ∑ x : Bool × Word n × Fin K,
        (if (x.1, x.2.1) = (b, u) then (armLabelDist G μ i).p x else 0) = _
    simp only [armLabelDist, Fintype.sum_prod_type]
    have h1 : ∀ b' : Bool, ∀ u' : Word n,
        (∑ k : Fin K, if (b', u') = (b, u) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k
        else 0) =
        if b' = b then if u' = u then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * ∑ k : Fin K, labelKer G μ i u b k
        else 0 else 0 := by
      intro b' u'
      by_cases hb : b' = b <;> by_cases hu : u' = u
      · subst hb; subst hu; simp [← Finset.mul_sum]
      · simp [hb, hu]
      · simp [hb, hu]
      · simp [hb, hu]
    simp_rw [h1, labelKer_sum_one, mul_one]
    have h2 : ∀ b' : Bool,
        (∑ u' : Word n, if b' = b then if u' = u then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0) =
        if b' = b then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 := by
      intro b'; split_ifs <;> simp
    simp_rw [h2]; simp
  have he_eq : (armLabelDist G μ i).Hcond (fun x => x.1) (fun x => x.2.1) = e_site μ i := by
    unfold e_site FinDist.Hcond FinDist.H
    have hm_u : (armLabelDist G μ i).map (fun x => x.2.1) = μ.map (FinDist.prefMask i.val) := by
      calc (armLabelDist G μ i).map (fun x => x.2.1)
          = ((armLabelDist G μ i).map (fun x => (x.1, x.2.1))).map Prod.snd := by
              rw [FinDist.map_comp]; rfl
        _ = (μ.map (fun w => (w i, FinDist.prefMask i.val w))).map Prod.snd := by rw [hm_bu]
        _ = μ.map (FinDist.prefMask i.val) := by rw [FinDist.map_comp]; rfl
    rw [hm_bu, hm_u]
  rw [← he_eq, ← armLabelDist_Hcond_bit_given_past_label G μ i]
  unfold FinDist.Hcond
  have heq1 : (armLabelDist G μ i).H (fun x => (x.2.2, x.2.1)) =
      (armLabelDist G μ i).H (fun x => x.2) :=
    (FinDist.H_eq_of_equiv (armLabelDist G μ i) (fun x => x.2) (Equiv.prodComm _ _))
  have heq2 : (armLabelDist G μ i).H (fun x => (x.2.2, (x.1, x.2.1))) =
      (armLabelDist G μ i).H (fun x => (x.1, x.2)) := by
    let e : (Bool × (Word n × Fin K)) ≃ (Fin K × (Bool × Word n)) :=
      { toFun := fun p => (p.2.2, (p.1, p.2.1))
        invFun := fun q => (q.2.1, (q.2.2, q.1))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    exact FinDist.H_eq_of_equiv (armLabelDist G μ i) (fun x => (x.1, x.2)) e
  rw [heq1, heq2]; ring

/-- The 4-arm lifted distribution on `Quad n × (Fin K)^4`. -/
noncomputable def liftedDist : FinDist (Quad n × (Fin K × Fin K × Fin K × Fin K)) where
  p x :=
    (resampDist μ).p x.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.1) (x.1.1 i) x.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.1) (x.1.2.1 i) x.2.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.2.1) (x.1.2.2.1 i) x.2.2.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.2.2) (x.1.2.2.2 i) x.2.2.2.2
  nonneg x :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((resampDist μ).nonneg x.1)
      (labelKer_nonneg G μ i _ _ _)) (labelKer_nonneg G μ i _ _ _))
      (labelKer_nonneg G μ i _ _ _)) (labelKer_nonneg G μ i _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : Quad n,
        ∑ k : Fin K × Fin K × Fin K × Fin K,
          (resampDist μ).p ω *
            labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2 =
        (resampDist μ).p ω := by
      intro ω
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
    simp_rw [hinner]
    exact (resampDist μ).sum_eq_one

lemma liftedDist_map_quad : (liftedDist G μ i).map Prod.fst = resampDist μ := by
  ext ω
  change ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
      (if x.1 = ω then (liftedDist G μ i).p x else 0) = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ω' : Quad n,
      (∑ k : Fin K × Fin K × Fin K × Fin K,
        if ω' = ω then (liftedDist G μ i).p (ω', k) else 0) =
      if ω' = ω then (resampDist μ).p ω' else 0 := by
    intro ω'
    simp only [liftedDist, Fintype.sum_prod_type]
    split_ifs
    · simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
    · simp
  simp_rw [h1]; simp

/-- Marginal of return 1 (bits, own pasts, and its two labels) equals `armLabelDist × armLabelDist`. -/
lemma liftedDist_map_ret1 :
    (liftedDist G μ i).map (fun x =>
      ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
       (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1)))) =
    (armLabelDist G μ i).prod (armLabelDist G μ i) := by
  ext ⟨⟨b1, ⟨u1, k1⟩⟩, ⟨b2, ⟨u2, k2⟩⟩⟩
  change ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
      (if ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
           (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))) =
          ((b1, (u1, k1)), (b2, (u2, k2))) then (liftedDist G μ i).p x else 0) =
      (armLabelDist G μ i).p (b1, (u1, k1)) * (armLabelDist G μ i).p (b2, (u2, k2))
  simp only [liftedDist, armLabelDist]
  rw [Fintype.sum_prod_type]
  have hsumK : ∀ ω : Quad n,
      (∑ k : Fin K × Fin K × Fin K × Fin K,
        if ((ω.1 i, FinDist.prefMask i.val ω.1, k.1), (ω.2.1 i, FinDist.prefMask i.val ω.2.1, k.2.1)) =
           ((b1, u1, k1), (b2, u2, k2)) then
          (resampDist μ).p ω *
            labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
        else 0) =
      if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
         (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then
        (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
      else 0 := by
    intro ω
    simp only [Fintype.sum_prod_type]
    by_cases h12 : (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
                   (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2)
    · rcases h12 with ⟨h1, h2⟩
      have hb1 : ω.1 i = b1 := (Prod.mk.inj h1).1
      have hu1 : FinDist.prefMask i.val ω.1 = u1 := (Prod.mk.inj h1).2
      have hb2 : ω.2.1 i = b2 := (Prod.mk.inj h2).1
      have hu2 : FinDist.prefMask i.val ω.2.1 = u2 := (Prod.mk.inj h2).2
      simp only [hb1, hu1, hb2, hu2, and_self, ↓reduceIte]
      have hstep : ∀ a b c d : Fin K,
          (if ((b1, u1, a), (b2, u2, b)) = ((b1, u1, k1), (b2, u2, k2)) then
            (resampDist μ).p ω * labelKer G μ i u1 b1 a * labelKer G μ i u2 b2 b *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0) =
          if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0 else 0 := by
        intro a b c d
        by_cases ha : a = k1 <;> by_cases hb' : b = k2
        · subst ha; subst hb'; simp
        · simp [ha, hb']
        · simp [ha, hb']
        · simp [ha, hb']
      simp_rw [hstep]
      have hcoll : ∀ a b : Fin K,
          (∑ c : Fin K, ∑ d : Fin K, if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0 else 0) =
          if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 else 0 := by
        intro a b
        split_ifs
        · simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
          rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
        · simp
        · simp
      simp_rw [hcoll]
      have hcoll2 : ∀ a : Fin K,
          (∑ b : Fin K, if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 else 0) =
          if a = k1 then (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 := by intro a; split_ifs <;> simp
      simp_rw [hcoll2]; simp
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      split_ifs with heq
      · exfalso; apply h12
        simp only [Prod.mk.injEq] at heq
        exact ⟨Prod.ext heq.1.1 heq.1.2.1, Prod.ext heq.2.1 heq.2.2.1⟩
      · rfl
  simp_rw [hsumK]
  have hfactor : ∑ ω : Quad n,
      (if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then
        (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
      else 0) =
      (∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0) *
      (labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hfactor]
  have hret1 : (∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
      (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0) =
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b1, u1) *
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b2, u2) := by
    have hm := congrArg (fun ν : FinDist (Word n × Word n) =>
        (ν.map (fun p => ((p.1 i, FinDist.prefMask i.val p.1),
                          (p.2 i, FinDist.prefMask i.val p.2)))).p ((b1, u1), (b2, u2)))
      (resampDist_map_ret1 μ)
    rw [FinDist.map_comp] at hm
    have hL : ((resampDist μ).map ((fun p : Word n × Word n =>
        ((p.1 i, FinDist.prefMask i.val p.1), (p.2 i, FinDist.prefMask i.val p.2))) ∘
        fun ω => (ω.1, ω.2.1))).p ((b1, u1), (b2, u2)) =
        ∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0 := by
      simp only [FinDist.map, Function.comp_apply, Prod.mk.injEq]
    have hR : ((μ.prod μ).map (fun p => ((p.1 i, FinDist.prefMask i.val p.1),
        (p.2 i, FinDist.prefMask i.val p.2)))).p ((b1, u1), (b2, u2)) =
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b1, u1) *
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b2, u2) := by
      simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : (x i, FinDist.prefMask i.val x) = (b1, u1) <;>
      by_cases hy : (y i, FinDist.prefMask i.val y) = (b2, u2) <;>
        simp [hx, hy]
    linarith
  rw [hret1]; ring

/-- Symmetry: return 2 marginal also equals `armLabelDist × armLabelDist`. -/
lemma liftedDist_map_ret2 :
    (liftedDist G μ i).map (fun x =>
      ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
       (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2)))) =
    (armLabelDist G μ i).prod (armLabelDist G μ i) := by
  classical
  let e : (Quad n × (Fin K × Fin K × Fin K × Fin K)) ≃
          (Quad n × (Fin K × Fin K × Fin K × Fin K)) :=
    { toFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1),
                         (x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1))
      invFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1),
                          (x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1))
      left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  have hinv : (liftedDist G μ i).map e = liftedDist G μ i := by
    ext x
    simp only [FinDist.map]
    refine (Equiv.sum_comp e.symm _).symm.trans ?_
    refine (Finset.sum_congr rfl fun y _ => by
      simp only [e.apply_symm_apply]; rfl).trans ?_
    refine (Finset.sum_eq_single x (fun y _ hne => by split_ifs with h; exact absurd h hne; rfl)
        (fun h => absurd (Finset.mem_univ x) h)).trans ?_
    simp only [↓reduceIte, liftedDist, e, Equiv.coe_fn_symm_mk]
    rw [resampDist_swap_returns_p μ x.1]; ring
  calc (liftedDist G μ i).map (fun x =>
        ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
         (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))
      = ((liftedDist G μ i).map e).map (fun x =>
          ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
           (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1)))) := by
          rw [FinDist.map_comp]; rfl
    _ = (armLabelDist G μ i).prod (armLabelDist G μ i) := by
          rw [hinv]; exact liftedDist_map_ret1 G μ i

lemma u_site_ge_label_binEnt :
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
      binEnt (G.nodes k₁ * G.nodes k₂) ≤ u_site μ i := by
  have hu1 : u_site μ i =
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i) (fun x => pastRet1 i x.1) := by
    unfold u_site
    rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
  rw [hu1]
  have hcond_le :
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i)
        (fun x => (pastRet1 i x.1, (x.2.1, x.2.2.1))) ≤
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i) (fun x => pastRet1 i x.1) :=
    FinDist.Hcond_le_Hcond_comp _ _ _ Prod.fst
  refine le_trans ?_ hcond_le
  -- Push down to `armLabelDist × armLabelDist`!
  have hpush : (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i)
      (fun x => (pastRet1 i x.1, (x.2.1, x.2.2.1))) =
      ((armLabelDist G μ i).prod (armLabelDist G μ i)).Hcond
        (fun y => y.1.1 || y.2.1) (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))) := by
    rw [← liftedDist_map_ret1 G μ i, FinDist.Hcond_map]; rfl
  rw [hpush, FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hmarg : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := by
    intro u₁ u₂ k₁ k₂
    change ∑ y : (Bool × Word n × Fin K) × (Bool × Word n × Fin K),
        (if ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)) = ((u₁, u₂), (k₁, k₂)) then
          ((armLabelDist G μ i).prod (armLabelDist G μ i)).p y else 0) = _
    simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
    have hsep : ∀ b₁ u₁' k₁' b₂ u₂' k₂',
        (if ((u₁', u₂'), (k₁', k₂')) = ((u₁, u₂), (k₁, k₂)) then
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁') *
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂')
        else 0) =
        (if (u₁', k₁') = (u₁, k₁) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁' else 0) *
        (if (u₂', k₂') = (u₂, k₂) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂' else 0) := by
      intro b₁ u₁' k₁' b₂ u₂' k₂'
      by_cases h1 : (u₁', k₁') = (u₁, k₁) <;> by_cases h2 : (u₂', k₂') = (u₂, k₂)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]; tauto
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∀ u k, ∑ b : Bool, ∑ u' : Word n, ∑ k' : Fin K,
        (if (u', k') = (u, k) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
        (pastDist μ i).p u * pastBary G μ i u k := by
      intro u k
      have hs : ∀ b : Bool, ∀ u' : Word n,
          (∑ k' : Fin K, if (u', k') = (u, k) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
          if u' = u then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
          else 0 := by
        intro b u'
        by_cases hu : u' = u
        · subst hu; simp
        · simp [hu]
      simp_rw [hs]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bayes_joint_eq, Fintype.sum_bool]
      simp; ring
    rw [h1 u₁ k₁, h1 u₂ k₂]
  have hjoint0 : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => (y.1.1 || y.2.1, ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))))).p (false, ((u₁, u₂), (k₁, k₂))) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) *
        (G.nodes k₁ * G.nodes k₂) := by
    intro u₁ u₂ k₁ k₂
    change ∑ y : (Bool × Word n × Fin K) × (Bool × Word n × Fin K),
        (if (y.1.1 || y.2.1, ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))) = (false, ((u₁, u₂), (k₁, k₂))) then
          ((armLabelDist G μ i).prod (armLabelDist G μ i)).p y else 0) = _
    simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
    have hsep : ∀ b₁ u₁' k₁' b₂ u₂' k₂',
        (if (b₁ || b₂, ((u₁', u₂'), (k₁', k₂'))) = (false, ((u₁, u₂), (k₁, k₂))) then
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁') *
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂')
        else 0) =
        (if (b₁, (u₁', k₁')) = (false, (u₁, k₁)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁' else 0) *
        (if (b₂, (u₂', k₂')) = (false, (u₂, k₂)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂' else 0) := by
      intro b₁ u₁' k₁' b₂ u₂' k₂'
      by_cases h1 : b₁ = false ∧ u₁' = u₁ ∧ k₁' = k₁ <;>
      by_cases h2 : b₂ = false ∧ u₂' = u₂ ∧ k₂' = k₂
      · rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]; tauto
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∀ u k, ∑ b : Bool, ∑ u' : Word n, ∑ k' : Fin K,
        (if (b, (u', k')) = (false, (u, k)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
        (pastDist μ i).p u * pastBary G μ i u k * G.nodes k := by
      intro u k
      have hs : ∀ b : Bool, ∀ u' : Word n,
          (∑ k' : Fin K, if (b, (u', k')) = (false, (u, k)) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
          if b = false then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 else 0 := by
        intro b u'
        by_cases hb : b = false <;> by_cases hu : u' = u
        · subst hb; subst hu; simp
        · simp [hb, hu]
        · simp [hb, hu]
        · simp [hb, hu]
      simp_rw [hs]
      have hs2 : ∀ b : Bool,
          (∑ u' : Word n, if b = false then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 else 0) =
          if b = false then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 := by intro b; split_ifs <;> simp
      simp_rw [hs2, Fintype.sum_bool]
      simpa using bayes_joint_eq G μ i u false k
    rw [h1 u₁ k₁, h1 u₂ k₂]; ring
  have hterm : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (if h : 0 < (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
          (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) then
        (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
          (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) *
        (FinDist.condDist ((armLabelDist G μ i).prod (armLabelDist G μ i))
          (fun y => y.1.1 || y.2.1) (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))
          ((u₁, u₂), (k₁, k₂)) h).ent
      else 0) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) *
        binEnt (G.nodes k₁ * G.nodes k₂) := by
    intro u₁ u₂ k₁ k₂
    by_cases h : 0 < (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂))
    · simp only [h, ↓reduceDIte, FinDist.ent_bool]
      refine congrArg₂ (· * ·) (hmarg u₁ u₂ k₁ k₂) (congrArg binEnt ?_)
      simp only [FinDist.condDist, hjoint0 u₁ u₂ k₁ k₂, hmarg u₁ u₂ k₁ k₂]
      have hpos : 0 < ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := by rwa [← hmarg u₁ u₂ k₁ k₂]
      exact mul_div_cancel_left₀ _ hpos.ne'
    · simp only [h, ↓reduceDIte]
      have h0 : ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) = 0 := by
        rw [← hmarg u₁ u₂ k₁ k₂]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  simp_rw [hterm]
  have hreord :
      (∑ u₁ : Word n, ∑ u₂ : Word n, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
        ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂)) =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂) := by
    have hswap1 : ∀ u₁ : Word n,
        (∑ u₂ : Word n, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂)) =
        ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * (labelPrior G μ i).p k₂ *
            binEnt (G.nodes k₁ * G.nodes k₂) := by
      intro u₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [labelPrior_p]
      have : ∀ u₂ : Word n,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂) =
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * binEnt (G.nodes k₁ * G.nodes k₂) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have : ∀ u₁ : Word n,
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * (labelPrior G μ i).p k₂ *
          binEnt (G.nodes k₁ * G.nodes k₂) =
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((labelPrior G μ i).p k₂ * binEnt (G.nodes k₁ * G.nodes k₂)) := fun _ => by ring
    simp_rw [this, ← Finset.sum_mul, ← labelPrior_p]; ring
  rw [hreord]

/-- Conditional entropy of all 4 labels given `(quadWord ω i, pastQuad i ω)` splits exactly. -/
lemma liftedDist_Hcond_labels_given_quad :
    (liftedDist G μ i).Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) =
      4 * (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) := by
  rw [FinDist.Hcond_eq_sum_condDist]
  have hmarg : ∀ p : Fin 4 × Fin 4, ∀ f : Fin n → Fin 4 × Fin 4,
      ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) =
        ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) := by
    intro p f
    have := congrArg (fun ν : FinDist (Quad n) =>
      (ν.map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f)) (liftedDist_map_quad G μ i)
    rw [FinDist.map_comp] at this
    exact this
  let hker_dist : Word n → Bool → FinDist (Fin K) := fun u b =>
    { p := labelKer G μ i u b
      nonneg := labelKer_nonneg G μ i u b
      sum_eq_one := labelKer_sum_one G μ i u b }
  have hcond_prod : ∀ p f (h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)),
      FinDist.condDist (liftedDist G μ i) (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) (p, f) h =
      (hker_dist (extractPasts i f).1 (statePair p.1).1).prod
        ((hker_dist (extractPasts i f).2.1 (statePair p.1).2).prod
          ((hker_dist (extractPasts i f).2.2.1 (statePair p.2).1).prod
            (hker_dist (extractPasts i f).2.2.2 (statePair p.2).2))) := by
    intro p f h
    ext ⟨k₁, k₂, k₃, k₄⟩
    simp only [FinDist.condDist, FinDist.prod, hker_dist]
    have hnum : ((liftedDist G μ i).map (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1)))).p
        ((k₁, k₂, k₃, k₄), (p, f)) =
        ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) *
          (labelKer G μ i (extractPasts i f).1 (statePair p.1).1 k₁ *
           (labelKer G μ i (extractPasts i f).2.1 (statePair p.1).2 k₂ *
            (labelKer G μ i (extractPasts i f).2.2.1 (statePair p.2).1 k₃ *
             labelKer G μ i (extractPasts i f).2.2.2 (statePair p.2).2 k₄))) := by
      rw [hmarg p f]
      simp only [FinDist.map, liftedDist, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hcoll : ∑ k : Fin K × Fin K × Fin K × Fin K,
          (if (k, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂, k₃, k₄), (p, f)) then
            (resampDist μ).p ω *
              labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
          else 0) =
          if (quadWord ω i, pastQuad i ω) = (p, f) then
            (resampDist μ).p ω *
              labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k₁ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k₂ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k₃ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k₄
          else 0 := by
        have hstep : ∀ k : Fin K × Fin K × Fin K × Fin K,
            (if (k, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂, k₃, k₄), (p, f)) then
              (resampDist μ).p ω *
                labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
            else 0) =
            if k = (k₁, k₂, k₃, k₄) then
              if (quadWord ω i, pastQuad i ω) = (p, f) then
                (resampDist μ).p ω *
                  labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k₁ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k₂ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k₃ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k₄
              else 0
            else 0 := by
          intro k
          by_cases hk : k = (k₁, k₂, k₃, k₄)
          · subst hk; simp
          · simp [hk]
        simp_rw [hstep]; simp
      rw [hcoll]
      by_cases hpf : (quadWord ω i, pastQuad i ω) = (p, f)
      · simp only [hpf, ↓reduceIte]
        have hp_eq : quadWord ω i = p := (Prod.mk.inj hpf).1
        have hf_eq : pastQuad i ω = f := (Prod.mk.inj hpf).2
        have hbits1 : statePair p.1 = (ω.1 i, ω.2.1 i) := by
          rw [← hp_eq]; simp [quadWord, statePair_pairState]
        have hbits2 : statePair p.2 = (ω.2.2.1 i, ω.2.2.2 i) := by
          rw [← hp_eq]; simp [quadWord, statePair_pairState]
        have hpasts : extractPasts i f =
            (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1,
             FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2) := by
          rw [← hf_eq]; exact extractPasts_pastQuad i ω
        rw [hbits1, hbits2, hpasts]; ring
      · simp [hpf]
    rw [hnum, mul_div_cancel_left₀ _ h.ne']
  have hsum_ent : ∑ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
      (if h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
        ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
          (FinDist.condDist (liftedDist G μ i) (fun x => x.2)
            (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
      else 0) =
      ∑ ω : Quad n, (resampDist μ).p ω *
        ((hker_dist (FinDist.prefMask i.val ω.1) (ω.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.1) (ω.2.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i)).ent) := by
    have hstep1 : ∀ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
        (if h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
          ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
            (FinDist.condDist (liftedDist G μ i) (fun x => x.2)
              (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
        else 0) =
        ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p pf *
          ((hker_dist (extractPasts i pf.2).1 (statePair pf.1.1).1).ent +
           (hker_dist (extractPasts i pf.2).2.1 (statePair pf.1.1).2).ent +
           (hker_dist (extractPasts i pf.2).2.2.1 (statePair pf.1.2).1).ent +
           (hker_dist (extractPasts i pf.2).2.2.2 (statePair pf.1.2).2).ent) := by
      intro ⟨p, f⟩
      by_cases h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)
      · simp only [h, ↓reduceDIte]
        rw [hcond_prod p f h, hmarg p f, FinDist.ent_prod, FinDist.ent_prod, FinDist.ent_prod]
        ring
      · simp only [h, ↓reduceDIte]
        have h0 : ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) = 0 := by
          rw [← hmarg p f]
          exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
        rw [h0, zero_mul]
    simp_rw [hstep1]
    rw [FinDist.sum_map_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [quadWord, statePair_pairState, extractPasts_pastQuad]
  rw [hsum_ent]
  have hsingle : ∀ (proj : Quad n → Word n), (resampDist μ).map proj = μ →
      ∑ ω : Quad n, (resampDist μ).p ω * (hker_dist (FinDist.prefMask i.val (proj ω)) (proj ω i)).ent =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) := by
    intro proj hproj
    have h1 : ∑ ω : Quad n, (resampDist μ).p ω * (hker_dist (FinDist.prefMask i.val (proj ω)) (proj ω i)).ent =
        ∑ w : Word n, μ.p w * (hker_dist (FinDist.prefMask i.val w) (w i)).ent := by
      have hm := (FinDist.sum_map_mul (resampDist μ) proj
        (fun w => (hker_dist (FinDist.prefMask i.val w) (w i)).ent)).symm
      rw [hproj] at hm
      exact hm
    rw [h1]
    have h2 : ∑ w : Word n, μ.p w * (hker_dist (FinDist.prefMask i.val w) (w i)).ent =
        ∑ bu : Bool × Word n, (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p bu *
          (hker_dist bu.2 bu.1).ent :=
      (FinDist.sum_map_mul μ (fun w => (w i, FinDist.prefMask i.val w)) (fun bu => (hker_dist bu.2 bu.1).ent)).symm
    rw [h2, FinDist.Hcond_eq_sum_condDist]
    have hm_bu : (armLabelDist G μ i).map (fun x => (x.1, x.2.1)) =
        μ.map (fun w => (w i, FinDist.prefMask i.val w)) := by
      ext ⟨b, u⟩
      change ∑ x : Bool × Word n × Fin K,
          (if (x.1, x.2.1) = (b, u) then (armLabelDist G μ i).p x else 0) = _
      simp only [armLabelDist, Fintype.sum_prod_type]
      have hs : ∀ b' : Bool, ∀ u' : Word n,
          (∑ k : Fin K, if (b', u') = (b, u) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k else 0) =
          if b' = b then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0 := by
        intro b' u'; by_cases hb : b' = b <;> by_cases hu : u' = u
        · subst hb; subst hu; simp [← Finset.mul_sum, labelKer_sum_one]
        · simp [hb, hu]
        · simp [hb, hu]
        · simp [hb, hu]
      simp_rw [hs]
      have hs2 : ∀ b' : Bool,
          (∑ u' : Word n, if b' = b then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0) =
          if b' = b then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 := by
        intro b'; split_ifs <;> simp
      simp_rw [hs2]; simp
    refine Finset.sum_congr rfl fun ⟨b, u⟩ _ => ?_
    by_cases h : 0 < ((armLabelDist G μ i).map (fun x => (x.1, x.2.1))).p (b, u)
    · simp only [h, ↓reduceDIte]
      have hcd : FinDist.condDist (armLabelDist G μ i) (fun x => x.2.2)
          (fun x => (x.1, x.2.1)) (b, u) h = hker_dist u b := by
        ext k
        simp only [FinDist.condDist, hker_dist, hm_bu]
        have hnum : ((armLabelDist G μ i).map (fun x => (x.2.2, (x.1, x.2.1)))).p (k, (b, u)) =
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k := by
          change ∑ x : Bool × Word n × Fin K,
              (if (x.2.2, (x.1, x.2.1)) = (k, (b, u)) then (armLabelDist G μ i).p x else 0) = _
          simp only [armLabelDist, Fintype.sum_prod_type]
          have hs : ∀ b' u' k',
              (if (k', (b', u')) = (k, (b, u)) then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k'
              else 0) =
              if b' = b then if u' = u then if k' = k then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 else 0 := by
            intro b' u' k'
            by_cases h1 : b' = b <;> by_cases h2 : u' = u <;> by_cases h3 : k' = k
            · subst h1; subst h2; subst h3; simp
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
          simp_rw [hs]
          have hs1 : ∀ b' u',
              (∑ k' : Fin K, if b' = b then if u' = u then if k' = k then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 else 0) =
              if b' = b then if u' = u then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 := by intro b' u'; split_ifs <;> simp
          simp_rw [hs1]
          have hs2 : ∀ b',
              (∑ u' : Word n, if b' = b then if u' = u then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0) =
              if b' = b then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 := by intro b'; split_ifs <;> simp
          simp_rw [hs2]; simp
        rw [hnum]
        have hpos : 0 < (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) := by
          rwa [← hm_bu]
        exact mul_div_cancel_left₀ _ hpos.ne'
      rw [hcd, hm_bu]
    · simp only [h, ↓reduceDIte]
      have h0 : (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) = 0 := by
        rw [← hm_bu]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  have hp1 : (resampDist μ).map (fun ω => ω.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.1)
        = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map Prod.fst := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.fst := by rw [resampDist_map_ret1]
      _ = μ := FinDist.map_fst_prod μ μ
  have hp2 : (resampDist μ).map (fun ω => ω.2.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.1)
        = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map Prod.snd := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.snd := by rw [resampDist_map_ret1]
      _ = μ := FinDist.map_snd_prod μ μ
  have hp3 : (resampDist μ).map (fun ω => ω.2.2.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.2.1)
        = ((resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))).map Prod.fst := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.fst := by rw [resampDist_map_ret2]
      _ = μ := FinDist.map_fst_prod μ μ
  have hp4 : (resampDist μ).map (fun ω => ω.2.2.2) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.2.2)
        = ((resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))).map Prod.snd := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.snd := by rw [resampDist_map_ret2]
      _ = μ := FinDist.map_snd_prod μ μ
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsingle _ hp1, hsingle _ hp2, hsingle _ hp3, hsingle _ hp4]
  ring

lemma liftedDist_j_gap :
    j_site μ i - (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) ≤
      4 * (e_site μ i - ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)) := by
  have hj_lift : j_site μ i = (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) := by
    unfold j_site
    rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
  have hmi : (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) -
      (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) =
      (liftedDist G μ i).Hcond (fun x => x.2) (fun x => pastQuad i x.1) -
      (liftedDist G μ i).Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) := by
    unfold FinDist.Hcond
    have heq1 : (liftedDist G μ i).H (fun x => (quadWord x.1 i, (pastQuad i x.1, x.2))) =
        (liftedDist G μ i).H (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1))) := by
      let e : ((Fin 4 × Fin 4) × ((Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K))) ≃
              ((Fin K × Fin K × Fin K × Fin K) × ((Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4))) :=
        { toFun := fun p => (p.2.2, (p.1, p.2.1))
          invFun := fun q => (q.2.1, (q.2.2, q.1))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      exact (FinDist.H_eq_of_equiv _ _ e).symm
    have heq2 : (liftedDist G μ i).H (fun x => (pastQuad i x.1, x.2)) =
        (liftedDist G μ i).H (fun x => (x.2, pastQuad i x.1)) :=
      FinDist.H_swap _ _ _
    rw [heq1, heq2]; ring
  rw [hj_lift, hmi, liftedDist_Hcond_labels_given_quad, ← armLabelDist_mutual_info G μ i]
  have hsub : (liftedDist G μ i).Hcond (fun x => x.2) (fun x => pastQuad i x.1) ≤
      (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => pastQuad i x.1) := by
    have h1 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.1) (fun x => x.2.2) (fun x => pastQuad i x.1)
    have h2 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.2.1) (fun x => x.2.2.2) (fun x => pastQuad i x.1)
    have h3 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2) (fun x => pastQuad i x.1)
    linarith
  have hd1 : (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => FinDist.prefMask i.val x.1.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm1 : (liftedDist G μ i).map (fun x => (x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
                 (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))))).map Prod.fst := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.fst := by
                rw [liftedDist_map_ret1]
          _ = armLabelDist G μ i := FinDist.map_fst_prod _ _
      rw [← hm1, FinDist.Hcond_map]; rfl
    linarith
  have hd2 : (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => FinDist.prefMask i.val x.1.2.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm2 : (liftedDist G μ i).map (fun x => (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
                 (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))))).map Prod.snd := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.snd := by
                rw [liftedDist_map_ret1]
          _ = armLabelDist G μ i := FinDist.map_snd_prod _ _
      rw [← hm2, FinDist.Hcond_map]; rfl
    linarith
  have hd3 : (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.2.1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => FinDist.prefMask i.val x.1.2.2.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm3 : (liftedDist G μ i).map (fun x => (x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
                 (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))).map Prod.fst := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.fst := by
                rw [liftedDist_map_ret2]
          _ = armLabelDist G μ i := FinDist.map_fst_prod _ _
      rw [← hm3, FinDist.Hcond_map]; rfl
    linarith
  have hd4 : (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.2.2)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.2.2)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => FinDist.prefMask i.val x.1.2.2.2) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm4 : (liftedDist G μ i).map (fun x => (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
                 (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))).map Prod.snd := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.snd := by
                rw [liftedDist_map_ret2]
          _ = armLabelDist G μ i := FinDist.map_snd_prod _ _
      rw [← hm4, FinDist.Hcond_map]; rfl
    linarith
  linarith

/-- **Master Refinement Site Bound**: reduces `S_site μ i` to an expectation over
independent grid labels `(k₁, k₂) ~ labelPrior × labelPrior`. -/
theorem refinement_site_bound
    (tWeight : Fin K → Fin K → Fin 4 → ℝ)
    (ht_pos : ∀ k₁ k₂ s, 0 < tWeight k₁ k₂ s)
    (htable : ∀ k₁ k₂ k₃ k₄ : Fin K, ∀ J : FinDist (Fin 4 × Fin 4),
      (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
      ∑ p : Fin 4 × Fin 4, J.p p * Real.log (tWeight k₁ k₂ p.1 * tWeight k₃ k₄ p.2) ≤
        W_table J - J.ent) :
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
      (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
        (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
        binEnt (G.nodes k₁ * G.nodes k₂) -
        (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) ≤ S_site μ i := by
  let w' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
    (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
      (fun x => (pastQuad i x.1, x.2))
  let j' : ℝ := (liftedDist G μ i).Hcond (fun x => quadWord x.1 i)
    (fun x => (pastQuad i x.1, x.2))
  have hw_ge : w' ≤ w_site μ i := by
    unfold w' w_site
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
    have hpush : (resampDist μ).Hcond (fun ω => crossBit m (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
        (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
          (fun x => pastQuad i x.1) := by
      rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
    rw [hpush]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ Prod.fst
  -- Fiberwise application of `htable` on `w' - j'`!
  have hwj_ge :
      ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) ≤ w' - j' := by
    set cond := fun x : Quad n × (Fin K × Fin K × Fin K × Fin K) => (pastQuad i x.1, x.2)
    have hw'_fib : w' = ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
        ((liftedDist G μ i).map cond).p fk *
          W_table (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk)
      else 0 := by
      unfold w' W_table
      have hm_eq : ∀ m : Fin 4,
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond =
          ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
            ((liftedDist G μ i).map cond).p fk *
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).H
                (fun p => crossBit m p.1 p.2)
          else 0 := by
        intro m
        rw [FinDist.Hcond_eq_sum_condDist]
        refine Finset.sum_congr rfl fun fk _ => ?_
        split_ifs with hfk
        · congr 1
          unfold FinDist.H
          congr 1
          ext b
          simp only [FinDist.map, FinDist.condDist]
          have hite_div : ∀ p : Fin 4 × Fin 4,
              (if crossBit m p.1 p.2 = b then
                (∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0) /
                  ∑ x, if cond x = fk then (liftedDist G μ i).p x else 0
              else 0) =
              (if crossBit m p.1 p.2 = b then
                ∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0
              else 0) / ∑ x, if cond x = fk then (liftedDist G μ i).p x else 0 := fun p => by
            split_ifs <;> simp
          simp_rw [hite_div, ← Finset.sum_div]
          congr 1
          have hpush : ∀ p : Fin 4 × Fin 4,
              (if crossBit m p.1 p.2 = b then
                ∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0
              else 0) =
              ∑ x, if crossBit m p.1 p.2 = b then
                if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0 else 0 := by
            intro p; split_ifs <;> simp
          simp_rw [hpush]
          rw [Finset.sum_comm]
          symm
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ p : Fin 4 × Fin 4, (if crossBit m p.1 p.2 = b then
                  if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0 else 0)
              = ∑ p : Fin 4 × Fin 4, if quadWord x.1 i = p then
                  if crossBit m p.1 p.2 = b ∧ cond x = fk then (liftedDist G μ i).p x else 0 else 0 :=
                Finset.sum_congr rfl fun p _ => by
                  by_cases h1 : quadWord x.1 i = p
                  · subst h1; by_cases h2 : crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2 = b <;>
                      by_cases h3 : cond x = fk <;> simp [h2, h3]
                  · simp [h1]
            _ = if (crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2, cond x) = (b, fk) then
                  (liftedDist G μ i).p x else 0 := by simp [Prod.mk.injEq]
        · rfl
      change (1 / 4 : ℝ) * ∑ m : Fin 4,
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond = _
      simp_rw [hm_eq]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs with hfk
      · rw [← Finset.mul_sum]; ring
      · simp
    have hj'_fib : j' = ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
        ((liftedDist G μ i).map cond).p fk *
          (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).ent
      else 0 := FinDist.Hcond_eq_sum_condDist _ _ _
    have hL_fib : ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
        ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
          ((liftedDist G μ i).map cond).p fk *
            ∑ p : Fin 4 × Fin 4,
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).p p *
                Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2)
        else 0 := by
      have hterm : ∀ fk,
          (if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
            ((liftedDist G μ i).map cond).p fk *
              ∑ p : Fin 4 × Fin 4,
                (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).p p *
                  Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2)
          else 0) =
          ∑ p : Fin 4 × Fin 4,
            ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) *
              Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2) := by
        intro fk
        by_cases hfk : 0 < ((liftedDist G μ i).map cond).p fk
        · simp only [hfk, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FinDist.condDist]
          rw [← mul_assoc, mul_div_cancel₀ _ hfk.ne']
        · simp only [hfk, ↓reduceDIte]
          have h0 : ((liftedDist G μ i).map cond).p fk = 0 :=
            le_antisymm (le_of_not_gt hfk) ((FinDist.map _ _).nonneg _)
          symm
          refine Finset.sum_eq_zero fun p _ => ?_
          have hp0 : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            have hle : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) ≤
                ((liftedDist G μ i).map cond).p fk := by
              simp only [FinDist.map]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact (liftedDist G μ i).nonneg x
              · exact le_rfl
            linarith [((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).nonneg (p, fk)]
          rw [hp0, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', FinDist.sum_map_mul]
    rw [hw'_fib, hj'_fib, hL_fib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun fk _ => ?_
    split_ifs with hfk
    · rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left (htable fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2 _ ?_) hfk.le
      intro p hnc
      simp only [FinDist.condDist]
      have hnum0 : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
        simp only [FinDist.map]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with heq
        · by_contra hne
          have hpos : 0 < (liftedDist G μ i).p x :=
            lt_of_le_of_ne ((liftedDist G μ i).nonneg x) (Ne.symm hne)
          have hr_pos : 0 < (resampDist μ).p x.1 := by
            by_contra hle
            have hr0 : (resampDist μ).p x.1 = 0 := le_antisymm (le_of_not_gt hle) ((resampDist μ).nonneg x.1)
            simp only [liftedDist, hr0, zero_mul] at hpos
            exact lt_irrefl 0 hpos
          have hcompat := congrFun (resampDist_support_compat μ hr_pos) i
          simp only [bitOr] at hcompat
          have hc : isCompat (quadWord x.1 i).1 (quadWord x.1 i).2 = true :=
            (isCompat_pairState _ _ _ _).mpr hcompat
          rw [(Prod.mk.inj heq).1] at hc
          rw [hnc] at hc
          exact Bool.false_ne_true hc
        · rfl
      rw [hnum0, zero_div]
    · simp
  -- Evaluate the log expectation on the LHS using the return-1 and return-2 marginals!
  have hlog_eval :
      ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
      2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s) := by
    have hsplit : ∀ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
        (liftedDist G μ i).p x * Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1) +
        (liftedDist G μ i).p x * Real.log (tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) := by
      intro x
      rw [Real.log_mul (ht_pos _ _ _).ne' (ht_pos _ _ _).ne', mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hret_log : ∀ (proj : (Quad n × (Fin K × Fin K × Fin K × Fin K)) →
          (Bool × Word n × Fin K) × (Bool × Word n × Fin K)),
        (liftedDist G μ i).map proj = (armLabelDist G μ i).prod (armLabelDist G μ i) →
        ∑ x, (liftedDist G μ i).p x *
          Real.log (tWeight (proj x).1.2.2 (proj x).2.2.2 (pairState (proj x).1.1 (proj x).2.1)) =
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s) := by
      intro proj hproj
      have h1 := (FinDist.sum_map_mul (liftedDist G μ i) proj
        (fun y => Real.log (tWeight y.1.2.2 y.2.2.2 (pairState y.1.1 y.2.1)))).symm
      rw [h1, hproj]
      simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
      simp_rw [bayes_joint_eq]
      have hswap :
          (∑ b₁ : Bool, ∑ u₁ : Word n, ∑ k₁ : Fin K,
            ∑ b₂ : Bool, ∑ u₂ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
          ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
            ∑ b₁ : Bool, ∑ b₂ : Bool,
              ((if b₁ then 1 - G.nodes k₁ else G.nodes k₁) *
               (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
        -- Pull `u₁, u₂` sums inside!
        have hstep1 : ∀ b₁ u₁ k₁ b₂,
            (∑ u₂ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
            ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
          intro b₁ u₁ k₁ b₂
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [labelPrior_p]
          have : ∀ u₂ : Word n,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) =
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              (if b₂ then 1 - G.nodes k₂ else G.nodes k₂) * Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        simp_rw [hstep1]
        have hstep2 : ∀ b₁,
            (∑ u₁ : Word n, ∑ k₁ : Fin K, ∑ b₂ : Bool, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
            ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ b₂ : Bool,
              ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
          intro b₁
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          have hswap_b2 : (∑ b₂ : Bool, ∑ u₁ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
              ∑ k₂ : Fin K, ∑ b₂ : Bool,
              ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
            have h1 : ∀ b₂ : Bool,
                (∑ u₁ : Word n, ∑ k₂ : Fin K,
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
                ∑ k₂ : Fin K,
                  ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
              intro b₂
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              have : ∀ u₁ : Word n,
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) =
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
                  ((if b₁ then 1 - G.nodes k₁ else G.nodes k₁) *
                   ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                   Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) := fun _ => by ring
              simp_rw [this, ← Finset.sum_mul, ← labelPrior_p]; ring
            simp_rw [h1]
            exact Finset.sum_comm
          exact hswap_b2
        simp_rw [hstep2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      congr 1
      rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp pairStateEquiv.symm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : pairState (pairStateEquiv.symm s).1 (pairStateEquiv.symm s).2 = s :=
        pairStateEquiv.apply_symm_apply s
      rw [← stateProb_pairState, hs]
    have hr1 := hret_log _ (liftedDist_map_ret1 G μ i)
    have hr2 := hret_log _ (liftedDist_map_ret2 G μ i)
    change (∑ x, (liftedDist G μ i).p x *
        Real.log (tWeight x.2.1 x.2.2.1 (pairState (x.1.1 i) (x.1.2.1 i)))) +
      (∑ x, (liftedDist G μ i).p x *
        Real.log (tWeight x.2.2.2.1 x.2.2.2.2 (pairState (x.1.2.2.1 i) (x.1.2.2.2 i)))) = _
    rw [hr1, hr2]; ring
  -- Combine `hw_ge`, `hwj_ge`, `hlog_eval`, `liftedDist_j_gap`, `labelPrior_ent_gap`, `u_site_ge_label_binEnt`!
  have hj_gap := liftedDist_j_gap G μ i
  have hent_gap := labelPrior_ent_gap G μ i
  have hu_ge := u_site_ge_label_binEnt G μ i
  set e' := ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)
  set errSum := ∑ k : Fin K, (labelPrior G μ i).p k * G.err k
  have hS_step : (w' - j') + e' +
      (∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂)) - 3 * errSum ≤ S_site μ i := by
    unfold S_site
    dsimp only [e', errSum] at hent_gap hj_gap ⊢
    linarith
  have hsym_avg : ∀ f : Fin K → ℝ,
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
      ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
    intro f
    have hsplit : ∀ k₁ k₂ : Fin K,
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ * ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
        (1 / 2 : ℝ) * ((labelPrior G μ i).p k₁ * f k₁ * (labelPrior G μ i).p k₂) +
        (1 / 2 : ℝ) * ((labelPrior G μ i).p k₁ * ((labelPrior G μ i).p k₂ * f k₂)) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ k₁ : Fin K, (labelPrior G μ i).p k₁ * f k₁ * ∑ k₂ : Fin K, (labelPrior G μ i).p k₂ =
        ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
      simp_rw [(labelPrior G μ i).sum_eq_one, mul_one]
    have h2 : ∑ k₁ : Fin K, (labelPrior G μ i).p k₁ * ∑ k₂ : Fin K, (labelPrior G μ i).p k₂ * f k₂ =
        ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
      rw [← Finset.sum_mul, (labelPrior G μ i).sum_eq_one, one_mul]
    rw [h1, h2]; ring
  have hLHS_eq :
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
          (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
          binEnt (G.nodes k₁ * G.nodes k₂) -
          (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) =
      (2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
      e' +
      (∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂)) -
      3 * errSum := by
    have hrew : ∀ k₁ k₂ : Fin K,
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
            (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
            binEnt (G.nodes k₁ * G.nodes k₂) -
            (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) =
        2 * ((labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ((1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂))) +
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ * binEnt (G.nodes k₁ * G.nodes k₂) -
        3 * ((labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ((1 / 2 : ℝ) * (G.err k₁ + G.err k₂))) := fun _ _ => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym_avg (fun k => binEnt (G.nodes k)), hsym_avg G.err]
  rw [hLHS_eq]
  linarith

end SingleSite

end C6
