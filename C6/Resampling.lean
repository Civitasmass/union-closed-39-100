/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6.Entropy

/-!
# Posterior Two-Return Resampling and Coordinate Accounting (`C6.Resampling`)

Given any finite word distribution `μ` on `Fin n → Bool`, constructs the common-receipt
two-return law `resampDist μ` on `(Word n)^4`, proves the posterior factorization
`H(D) = 4 H(X) - H(Z)`, cross-union symmetry `H(U_{ab}) = H(U_{11})`, coordinate
accounting `H(U) + 2 H(Z) - 3 H(X) ≥ ∑ i, S_site μ i`, the single-return forecast
formulas for `(m_i, e_i, u_i)`, and the low-entropy decomposition `j_i ≤ v_i + 2(2e_i - u_i)`.
-/

@[expose] public section

open scoped BigOperators

namespace C6

/-- Binary word of length `n`, with `false` = omitted (`0`) and `true` = present (`1`). -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Coordinatewise union (logical OR). -/
def bitOr {n : ℕ} (x y : Word n) : Word n := fun i => x i || y i

lemma bitOr_comm {n : ℕ} (x y : Word n) : bitOr x y = bitOr y x := by
  funext i; simp [bitOr, Bool.or_comm]

/-- Four-arm word tuple `(X₁, Y₁, X₂, Y₂)` representing returns `A₁ = (X₁, Y₁)` and `A₂ = (X₂, Y₂)`. -/
abbrev Quad (n : ℕ) := Word n × Word n × Word n × Word n

/-- Encode a single return's bit pair `(a, b)` into `Fin 4`:
`0 = (false, false)` (both omit), `1 = (false, true)` (arm 1 omits),
`2 = (true, false)` (arm 2 omits), `3 = (true, true)` (neither omits). -/
def pairState (a b : Bool) : Fin 4 :=
  match a, b with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 3

/-- Decode `Fin 4` back to `Bool × Bool`. -/
def statePair (s : Fin 4) : Bool × Bool :=
  match s with
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)
  | ⟨3, _⟩ => (true, true)

def pairStateEquiv : Bool × Bool ≃ Fin 4 where
  toFun p := pairState p.1 p.2
  invFun := statePair
  left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  right_inv := fun s => by fin_cases s <;> rfl

lemma statePair_pairState (a b : Bool) : statePair (pairState a b) = (a, b) :=
  pairStateEquiv.left_inv (a, b)

lemma pairState_or_eq_false (a b : Bool) : (a || b) = false ↔ pairState a b = 0 := by
  cases a <;> cases b <;> decide

/-- Whether two return states `(d, f) : Fin 4 × Fin 4` share the same union receipt. -/
def isCompat (d f : Fin 4) : Bool := (d == 0) == (f == 0)

lemma isCompat_pairState (a₁ b₁ a₂ b₂ : Bool) :
    isCompat (pairState a₁ b₁) (pairState a₂ b₂) = true ↔ (a₁ || b₁) = (a₂ || b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- The `k`-th cross-union bit (`U₁₁, U₁₂, U₂₁, U₂₂`) from state pair `(d, f)`. -/
def crossBit (k : Fin 4) (d f : Fin 4) : Bool :=
  let p := statePair d
  let q := statePair f
  match k with
  | ⟨0, _⟩ => p.1 || q.1
  | ⟨1, _⟩ => p.1 || q.2
  | ⟨2, _⟩ => p.2 || q.1
  | ⟨3, _⟩ => p.2 || q.2

lemma crossBit_pairState (k : Fin 4) (a₁ b₁ a₂ b₂ : Bool) :
    crossBit k (pairState a₁ b₁) (pairState a₂ b₂) =
      match k with
      | ⟨0, _⟩ => a₁ || a₂
      | ⟨1, _⟩ => a₁ || b₂
      | ⟨2, _⟩ => b₁ || a₂
      | ⟨3, _⟩ => b₁ || b₂ := by
  fin_cases k <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

/-- Mean binary entropy `W(J)` of the four cross-union outputs of a joint table `J`. -/
noncomputable def W_table (J : FinDist (Fin 4 × Fin 4)) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4, J.H (fun p => crossBit k p.1 p.2)

/-! ### Common-Receipt Two-Return Distribution -/

section Resamp

variable {n : ℕ}

/-- Distribution of `Z = X ∨ Y` for independent `X, Y ~ μ`. -/
noncomputable def unionDist (μ : FinDist (Word n)) : FinDist (Word n) :=
  (μ.prod μ).map (fun p => bitOr p.1 p.2)

lemma unionDist_p (μ : FinDist (Word n)) (z : Word n) :
    (unionDist μ).p z = ∑ x : Word n, ∑ y : Word n, if bitOr x y = z then μ.p x * μ.p y else 0 := by
  simp only [unionDist, FinDist.map, FinDist.prod, Fintype.sum_prod_type]

lemma prod_eq_zero_of_union_eq_zero (μ : FinDist (Word n)) {x y : Word n}
    (hz : (unionDist μ).p (bitOr x y) = 0) : μ.p x * μ.p y = 0 := by
  have hle : μ.p x * μ.p y ≤ (unionDist μ).p (bitOr x y) := by
    rw [unionDist_p]
    have h1 : μ.p x * μ.p y ≤ ∑ y' : Word n, if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0 := by
      calc μ.p x * μ.p y = (if bitOr x y = bitOr x y then μ.p x * μ.p y else 0) := by simp
        _ ≤ _ := Finset.single_le_sum
            (f := fun y' => if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0)
            (fun y' _ => by split_ifs; exact mul_nonneg (μ.nonneg x) (μ.nonneg y'); exact le_rfl)
            (Finset.mem_univ y)
    have h2 : (∑ y' : Word n, if bitOr x y' = bitOr x y then μ.p x * μ.p y' else 0) ≤
        ∑ x' : Word n, ∑ y' : Word n, if bitOr x' y' = bitOr x y then μ.p x' * μ.p y' else 0 :=
      Finset.single_le_sum
        (f := fun x' => ∑ y' : Word n, if bitOr x' y' = bitOr x y then μ.p x' * μ.p y' else 0)
        (fun x' _ => Finset.sum_nonneg fun y' _ => by
          split_ifs; exact mul_nonneg (μ.nonneg x') (μ.nonneg y'); exact le_rfl)
        (Finset.mem_univ x)
    exact h1.trans h2
  have hnn : 0 ≤ μ.p x * μ.p y := mul_nonneg (μ.nonneg x) (μ.nonneg y)
  linarith

/-- The two-return posterior resampling distribution `D = (A₁, A₂)` conditionally i.i.d. given `Z`. -/
noncomputable def resampDist (μ : FinDist (Word n)) : FinDist (Quad n) where
  p ω :=
    let z := bitOr ω.1 ω.2.1
    if z = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p z then
      (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z
    else 0
  nonneg ω := by
    dsimp only
    split_ifs with h
    · exact div_nonneg (mul_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _))
        (mul_nonneg (μ.nonneg _) (μ.nonneg _))) h.2.le
    · exact le_rfl
  sum_eq_one := by
    have hsplit : ∀ ω : Quad n,
        (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p (bitOr ω.1 ω.2.1) then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p (bitOr ω.1 ω.2.1)
        else 0) =
        ∑ z : Word n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z
        else 0 := by
      intro ω
      have h1 : ∀ z : Word n,
          (if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
            (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z else 0) =
          (if z = bitOr ω.1 ω.2.1 then
            (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (unionDist μ).p (bitOr ω.1 ω.2.1) then
              (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p (bitOr ω.1 ω.2.1) else 0)
          else 0) := by
        intro z
        by_cases hz : z = bitOr ω.1 ω.2.1
        · subst hz; simp [eq_comm]
        · have hz' : ¬ bitOr ω.1 ω.2.1 = z := fun h => hz h.symm
          simp [hz, hz']
      simp_rw [h1]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hfib : ∀ z : Word n,
        (∑ ω : Quad n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          (μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z else 0) =
        (unionDist μ).p z := by
      intro z
      by_cases hz : 0 < (unionDist μ).p z
      · simp only [hz, and_true]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hfac : ∀ x₁ y₁ x₂ y₂ : Word n,
            (if bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z then
              (μ.p x₁ * μ.p y₁) * (μ.p x₂ * μ.p y₂) / (unionDist μ).p z else 0) =
            (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / (unionDist μ).p z) := by
          intro x₁ y₁ x₂ y₂
          by_cases h1 : bitOr x₁ y₁ = z <;> by_cases h2 : bitOr x₂ y₂ = z <;> simp [h1, h2]
          ring
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p]
        have h1 : ∑ x₁ : Word n, ∑ y₁ : Word n,
            (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) * ((unionDist μ).p z / (unionDist μ).p z) =
            (∑ x₁ : Word n, ∑ y₁ : Word n, if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((unionDist μ).p z / (unionDist μ).p z) := by
          simp_rw [← Finset.sum_mul]
        rw [h1, ← unionDist_p, div_self hz.ne', mul_one]
      · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
        exact (le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg z)).symm
    simp_rw [hfib]
    exact (unionDist μ).sum_eq_one

lemma resampDist_support_compat (μ : FinDist (Word n)) {ω : Quad n}
    (hω : 0 < (resampDist μ).p ω) : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 := by
  by_contra hne
  simp only [resampDist, hne, false_and, ↓reduceIte] at hω
  exact lt_irrefl 0 hω

lemma resampDist_map_ret1 (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => (ω.1, ω.2.1)) = μ.prod μ := by
  ext ⟨x₁, y₁⟩
  simp only [FinDist.map, resampDist, FinDist.prod]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ a b c d : Word n,
      (if (a, b) = (x₁, y₁) then
        if bitOr a b = bitOr c d ∧ 0 < (unionDist μ).p (bitOr a b) then
          (μ.p a * μ.p b) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr a b)
        else 0
      else 0) =
      if a = x₁ then if b = y₁ then
        if bitOr x₁ y₁ = bitOr c d ∧ 0 < (unionDist μ).p (bitOr x₁ y₁) then
          (μ.p x₁ * μ.p y₁) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr x₁ y₁)
        else 0
      else 0 else 0 := by
    intro a b c d
    by_cases ha : a = x₁ <;> by_cases hb : b = y₁
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp_rw [h1]
  have hcollapse : ∀ (g : Word n → Word n → ℝ),
      (∑ a : Word n, ∑ b : Word n, ∑ c : Word n, ∑ d : Word n,
        if a = x₁ then if b = y₁ then g c d else 0 else 0) =
      ∑ c : Word n, ∑ d : Word n, g c d := by
    intro g
    have s1 : ∀ a : Word n,
        (∑ b : Word n, ∑ c : Word n, ∑ d : Word n,
          if a = x₁ then if b = y₁ then g c d else 0 else 0) =
        if a = x₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := by
      intro a
      split_ifs
      · have s2 : ∀ b : Word n,
            (∑ c : Word n, ∑ d : Word n, if b = y₁ then g c d else 0) =
            if b = y₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := by
          intro b; split_ifs <;> simp
        simp_rw [s2]; simp
      · simp
    simp_rw [s1]; simp
  rw [hcollapse]
  by_cases hz : 0 < (unionDist μ).p (bitOr x₁ y₁)
  · simp only [hz, and_true]
    have hfac : ∀ c d : Word n,
        (if bitOr x₁ y₁ = bitOr c d then
          (μ.p x₁ * μ.p y₁) * (μ.p c * μ.p d) / (unionDist μ).p (bitOr x₁ y₁) else 0) =
        (μ.p x₁ * μ.p y₁) * ((if bitOr c d = bitOr x₁ y₁ then μ.p c * μ.p d else 0) /
          (unionDist μ).p (bitOr x₁ y₁)) := by
      intro c d; by_cases h : bitOr c d = bitOr x₁ y₁
      · simp [h]; ring
      · have h' : ¬ bitOr x₁ y₁ = bitOr c d := fun he => h he.symm
        simp [h, h']
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p, div_self hz.ne', mul_one]
  · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
    have hz0 : (unionDist μ).p (bitOr x₁ y₁) = 0 :=
      le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg _)
    exact (prod_eq_zero_of_union_eq_zero μ hz0).symm

lemma resampDist_swap_returns_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1) = (resampDist μ).p ω := by
  simp only [resampDist]
  by_cases h : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2
  · simp only [h, true_and, eq_comm]
    split_ifs <;> ring
  · have h' : ¬ bitOr ω.2.2.1 ω.2.2.2 = bitOr ω.1 ω.2.1 := fun he => h he.symm
    simp [h, h']

lemma resampDist_swap_ret1_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2) = (resampDist μ).p ω := by
  simp only [resampDist, bitOr_comm ω.2.1 ω.1]
  split_ifs <;> ring

lemma resampDist_swap_ret2_p (μ : FinDist (Word n)) (ω : Quad n) :
    (resampDist μ).p (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1) = (resampDist μ).p ω := by
  simp only [resampDist, bitOr_comm ω.2.2.2 ω.2.2.1]
  split_ifs <;> ring

lemma resampDist_map_ret2 (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2)) = μ.prod μ := by
  let e : Quad n ≃ Quad n :=
    { toFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      invFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hinv : (resampDist μ).map e = resampDist μ := by
    ext ω
    simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact resampDist_swap_returns_p μ ω
  calc (resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))
      = ((resampDist μ).map e).map (fun ω => (ω.1, ω.2.1)) := by
          rw [FinDist.map_comp]; rfl
    _ = (resampDist μ).map (fun ω => (ω.1, ω.2.1)) := by rw [hinv]
    _ = μ.prod μ := resampDist_map_ret1 μ

lemma resampDist_map_union (μ : FinDist (Word n)) :
    (resampDist μ).map (fun ω => bitOr ω.1 ω.2.1) = unionDist μ := by
  calc (resampDist μ).map (fun ω => bitOr ω.1 ω.2.1)
      = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map (fun p => bitOr p.1 p.2) := by
          rw [FinDist.map_comp]; rfl
    _ = unionDist μ := by rw [resampDist_map_ret1]; rfl

/-- Cross-union `U_k` for `k ∈ {0, 1, 2, 3}` corresponding to `(U₁₁, U₁₂, U₂₁, U₂₂)`. -/
def crossUnion (k : Fin 4) (ω : Quad n) : Word n :=
  match k with
  | ⟨0, _⟩ => bitOr ω.1 ω.2.2.1
  | ⟨1, _⟩ => bitOr ω.1 ω.2.2.2
  | ⟨2, _⟩ => bitOr ω.2.1 ω.2.2.1
  | ⟨3, _⟩ => bitOr ω.2.1 ω.2.2.2

lemma resampDist_map_crossUnion (μ : FinDist (Word n)) (k : Fin 4) :
    (resampDist μ).map (crossUnion k) = (resampDist μ).map (crossUnion 0) := by
  have hmap_equiv : ∀ (e : Quad n ≃ Quad n), (∀ ω, (resampDist μ).p (e.symm ω) = (resampDist μ).p ω) →
      (resampDist μ).map e = resampDist μ := by
    intro e he
    ext ω
    simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact he ω
  fin_cases k
  · rfl
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (resampDist_swap_ret2_p μ)
    calc (resampDist μ).map (crossUnion 1)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (resampDist_swap_ret1_p μ)
    calc (resampDist μ).map (crossUnion 2)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e fun ω => by
      simpa [e] using (resampDist_swap_ret2_p μ (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)).trans
        (resampDist_swap_ret1_p μ ω)
    calc (resampDist μ).map (crossUnion 3)
        = ((resampDist μ).map e).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl
      _ = (resampDist μ).map (crossUnion 0) := by rw [hinv]

/-- Exact posterior factorization identity: `H(D) = 4 H(X) - H(Z)`. -/
theorem resampDist_ent (μ : FinDist (Word n)) :
    (resampDist μ).ent = 4 * μ.ent - (unionDist μ).ent := by
  have h1 : (resampDist μ).ent =
      ∑ z : Word n, ∑ ω : Quad n,
        if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
        else 0 := by
    unfold FinDist.ent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hterm : ∀ z : Word n,
        (if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
        else 0) =
        if z = bitOr ω.1 ω.2.1 then Real.negMulLog ((resampDist μ).p ω) else 0 := by
      intro z
      by_cases hz : z = bitOr ω.1 ω.2.1
      · subst hz
        simp only [resampDist, ↓reduceIte, true_and, eq_comm]
        split_ifs <;> simp
      · have hz' : ¬ bitOr ω.1 ω.2.1 = z := fun h => hz h.symm
        simp [hz, hz']
    simp_rw [hterm]; simp
  rw [h1]
  have hfib : ∀ z : Word n,
      (∑ ω : Quad n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
        Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
      else 0) =
      2 * (∑ x : Word n, ∑ y : Word n, if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) -
        Real.negMulLog ((unionDist μ).p z) := by
    intro z
    by_cases hz : 0 < (unionDist μ).p z
    · simp only [hz, and_true]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      set q := (unionDist μ).p z
      have hq_ne : q ≠ 0 := hz.ne'
      have hexp : ∀ x₁ y₁ x₂ y₂ : Word n,
          (if bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z then
            Real.negMulLog ((μ.p x₁ * μ.p y₁) * (μ.p x₂ * μ.p y₂) / q) else 0) =
          (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) +
          ((if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) / q) *
            (if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0) +
          (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) * Real.log q := by
        intro x₁ y₁ x₂ y₂
        by_cases h12 : bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z
        · simp only [h12.1, h12.2, and_self, ↓reduceIte]
          set p1 := μ.p x₁ * μ.p y₁
          set p2 := μ.p x₂ * μ.p y₂
          by_cases hp1 : p1 = 0
          · simp [hp1]
          · by_cases hp2 : p2 = 0
            · simp [hp2]
            · have hp12 : p1 * p2 ≠ 0 := mul_ne_zero hp1 hp2
              simp only [Real.negMulLog]
              rw [Real.log_div hp12 hq_ne, Real.log_mul hp1 hp2]
              field_simp [hq_ne]; ring
        · by_cases h1' : bitOr x₁ y₁ = z
          · have h2' : ¬ bitOr x₂ y₂ = z := fun h2 => h12 ⟨h1', h2⟩
            simp [h1', h2']
          · simp [h1']
      simp_rw [hexp, Finset.sum_add_distrib]
      have hA : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) =
          ∑ x₁ : Word n, ∑ y₁ : Word n, if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p]
        change ∑ x₁ : Word n, ∑ y₁ : Word n,
            (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) * (q / q) = _
        rw [div_self hq_ne]; simp
      have hB : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          ((if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) / q) *
            (if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0) =
          ∑ x₂ : Word n, ∑ y₂ : Word n, if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← unionDist_p]
        change (q / q) * _ = _
        rw [div_self hq_ne, one_mul]
      have hC : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) * Real.log q =
          -Real.negMulLog q := by
        have hmul : ∀ a b : ℝ, a * b * Real.log q = a * (b * Real.log q) := fun a b => by ring
        simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← unionDist_p]
        change q * (q / q * Real.log q) = -Real.negMulLog q
        rw [div_self hq_ne, one_mul, Real.negMulLog]; ring
      rw [hA, hB, hC]; ring
    · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
      have hz0 : (unionDist μ).p z = 0 := le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg z)
      have hzero : ∀ x y : Word n, bitOr x y = z → μ.p x * μ.p y = 0 := fun x y hxy =>
        prod_eq_zero_of_union_eq_zero μ (by rwa [hxy])
      have hsum0 : ∑ x : Word n, ∑ y : Word n,
          (if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hxy
        · simp [hzero x y hxy]
        · rfl
      rw [hsum0, hz0]; simp
  simp_rw [hfib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprod_sum : ∑ z : Word n, ∑ x : Word n, ∑ y : Word n,
      (if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) = (μ.prod μ).ent := by
    rw [Finset.sum_comm]
    have hmid : ∀ x : Word n,
        (∑ z : Word n, ∑ y : Word n, if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) =
        ∑ y : Word n, Real.negMulLog (μ.p x * μ.p y) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by simp
    simp_rw [hmid]
    simp only [FinDist.ent, FinDist.prod, Fintype.sum_prod_type]
  rw [hprod_sum, FinDist.ent_prod]
  change 2 * (μ.ent + μ.ent) - (unionDist μ).ent = 4 * μ.ent - (unionDist μ).ent
  ring

/-! ### Coordinate Accounting (`b = 1, γ = 1`) -/

/-- The coordinatewise joint state word `(d_i, f_i) : Fin 4 × Fin 4`. -/
def quadWord (ω : Quad n) : Fin n → (Fin 4 × Fin 4) :=
  fun i => (pairState (ω.1 i) (ω.2.1 i), pairState (ω.2.2.1 i) (ω.2.2.2 i))

/-- Joint past `F_i = D_{<i}` represented via `prefMask`. -/
def pastQuad (i : Fin n) (ω : Quad n) : Fin n → (Fin 4 × Fin 4) :=
  FinDist.prefMask i.val (quadWord ω)

/-- Single-return past `A_{1,<i}` represented via `prefMask`. -/
def pastRet1 (i : Fin n) (ω : Quad n) : Word n × Word n :=
  (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1)

/-- Second-return past `A_{2,<i}` represented via `prefMask`. -/
def pastRet2 (i : Fin n) (ω : Quad n) : Word n × Word n :=
  (FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2)

/-- Extract the four own-arm pasts `(X₁_{<i}, Y₁_{<i}, X₂_{<i}, Y₂_{<i})` from `pastQuad i ω`. -/
def extractPasts (i : Fin n) (f : Fin n → (Fin 4 × Fin 4)) : Quad n :=
  (fun j => if j.val < i.val then (statePair (f j).1).1 else false,
   fun j => if j.val < i.val then (statePair (f j).1).2 else false,
   fun j => if j.val < i.val then (statePair (f j).2).1 else false,
   fun j => if j.val < i.val then (statePair (f j).2).2 else false)

lemma extractPasts_pastQuad (i : Fin n) (ω : Quad n) :
    extractPasts i (pastQuad i ω) =
      (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1,
       FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2) := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_)
    (Prod.ext (funext fun j => ?_) (funext fun j => ?_))) <;>
  · simp only [extractPasts, pastQuad, quadWord, FinDist.prefMask]
    split_ifs <;> simp [statePair_pairState]

lemma pastRet1_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet1 i ω = ((extractPasts i (pastQuad i ω)).1, (extractPasts i (pastQuad i ω)).2.1) := by
  rw [extractPasts_pastQuad]; rfl

lemma pastRet2_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet2 i ω = ((extractPasts i (pastQuad i ω)).2.2.1, (extractPasts i (pastQuad i ω)).2.2.2) := by
  rw [extractPasts_pastQuad]; rfl

/-- Single-site quantities `e_i, j_i, w_i, u_i, v_i, S_i`. -/
noncomputable def e_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  μ.Hcond (fun x => x i) (FinDist.prefMask i.val)

noncomputable def j_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => quadWord ω i) (pastQuad i)

noncomputable def w_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4,
    (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)

noncomputable def u_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastRet1 i)

noncomputable def v_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastQuad i)

noncomputable def S_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  w_site μ i - j_site μ i + e_site μ i + u_site μ i

/-- Exact coordinate accounting: `∑ i, S_site μ i ≤ H(U₁₁) + 2 H(Z) - 3 H(X)`. -/
theorem resamp_sum_S_le (μ : FinDist (Word n)) :
    ∑ i : Fin n, S_site μ i ≤
      (resampDist μ).H (crossUnion 0) + 2 * (unionDist μ).ent - 3 * μ.ent := by
  have hsum_e : ∑ i : Fin n, e_site μ i = μ.ent := by
    have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
    simpa [e_site, FinDist.H, FinDist.map_id] using h.symm
  have hsum_j : ∑ i : Fin n, j_site μ i = 4 * μ.ent - (unionDist μ).ent := by
    have hchain := FinDist.H_word_chain_rule (resampDist μ) (quadWord (n := n))
    have hinj : Function.Injective (quadWord (n := n)) := by
      intro ω₁ ω₂ h
      have hcoord : ∀ i : Fin n,
          (ω₁.1 i = ω₂.1 i) ∧ (ω₁.2.1 i = ω₂.2.1 i) ∧
          (ω₁.2.2.1 i = ω₂.2.2.1 i) ∧ (ω₁.2.2.2 i = ω₂.2.2.2 i) := by
        intro i
        have hi := congrFun h i
        simp only [quadWord, Prod.mk.injEq] at hi
        have h1 := congrArg statePair hi.1
        have h2 := congrArg statePair hi.2
        simp only [statePair_pairState, Prod.mk.injEq] at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      cases ω₁ with | mk a₁ r₁ => cases r₁ with | mk b₁ r₂ => cases r₂ with | mk c₁ d₁ =>
      cases ω₂ with | mk a₂ r₁' => cases r₁' with | mk b₂ r₂' => cases r₂' with | mk c₂ d₂ =>
      simp only [Prod.mk.injEq]
      refine ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2.1,
              funext fun i => (hcoord i).2.2.1, funext fun i => (hcoord i).2.2.2⟩
    have hH : (resampDist μ).H (quadWord (n := n)) = (resampDist μ).ent :=
      FinDist.ent_map_of_injective (resampDist μ) hinj
    rw [← resampDist_ent μ, ← hH]
    exact hchain.symm
  have hsum_w : ∑ i : Fin n, w_site μ i ≤ (resampDist μ).H (crossUnion 0) := by
    have hw_le : ∀ i : Fin n, ∀ k : Fin 4,
        (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        (resampDist μ).Hcond (fun ω => crossUnion k ω i) (fun ω => FinDist.prefMask i.val (crossUnion k ω)) := by
      intro i k
      have hbit : (fun ω : Quad n => crossBit k (quadWord ω i).1 (quadWord ω i).2) =
          (fun ω : Quad n => crossUnion k ω i) := by
        funext ω
        fin_cases k <;> simp [quadWord, crossUnion, bitOr, crossBit_pairState]
      rw [hbit]
      let φ : (Fin n → Fin 4 × Fin 4) → Word n :=
        fun f j => if j.val < i.val then crossBit k (f j).1 (f j).2 else false
      have hcomp : (fun ω : Quad n => FinDist.prefMask i.val (crossUnion k ω)) =
          fun ω => φ (pastQuad i ω) := by
        funext ω j
        simp only [φ, pastQuad, FinDist.prefMask, quadWord]
        split_ifs
        · fin_cases k <;> simp [crossUnion, bitOr, crossBit_pairState]
        · rfl
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp (resampDist μ) _ (pastQuad i) φ
    have hsum_k : ∀ k : Fin 4,
        ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        (resampDist μ).H (crossUnion 0) := by
      intro k
      calc ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)
          ≤ ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossUnion k ω i)
              (fun ω => FinDist.prefMask i.val (crossUnion k ω)) :=
            Finset.sum_le_sum fun i _ => hw_le i k
        _ = (resampDist μ).H (crossUnion k) := (FinDist.H_word_chain_rule (resampDist μ) (crossUnion k)).symm
        _ = (resampDist μ).H (crossUnion 0) := by
            unfold FinDist.H; rw [resampDist_map_crossUnion μ k]
    unfold w_site
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h4 : ∑ k : Fin 4, ∑ i : Fin n,
        (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        ∑ _k : Fin 4, (resampDist μ).H (crossUnion 0) :=
      Finset.sum_le_sum fun k _ => hsum_k k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
    linarith
  have hsum_u : ∑ i : Fin n, u_site μ i ≤ (unionDist μ).ent := by
    have hu_le : ∀ i : Fin n,
        u_site μ i ≤ (resampDist μ).Hcond (fun ω => bitOr ω.1 ω.2.1 i)
          (fun ω => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) := by
      intro i
      let φ : Word n × Word n → Word n :=
        fun p j => if j.val < i.val then p.1 j || p.2 j else false
      have hcomp : (fun ω : Quad n => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) =
          fun ω => φ (pastRet1 i ω) := by
        funext ω j
        simp only [φ, pastRet1, FinDist.prefMask, bitOr]
        split_ifs <;> rfl
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp (resampDist μ) (fun ω => ω.1 i || ω.2.1 i) (pastRet1 i) φ
    calc ∑ i : Fin n, u_site μ i
        ≤ ∑ i : Fin n, (resampDist μ).Hcond (fun ω => bitOr ω.1 ω.2.1 i)
            (fun ω => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) :=
          Finset.sum_le_sum fun i _ => hu_le i
      _ = (resampDist μ).H (fun ω => bitOr ω.1 ω.2.1) :=
          (FinDist.H_word_chain_rule (resampDist μ) (fun ω => bitOr ω.1 ω.2.1)).symm
      _ = (unionDist μ).ent := by unfold FinDist.H; rw [resampDist_map_union μ]
  unfold S_site
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-! ### Single-Return Forecasts and Low-Entropy Bounds -/

/-- Past prefix distribution `π_i` of a single word `X ~ μ` at coordinate `i`. -/
noncomputable def pastDist (μ : FinDist (Word n)) (i : Fin n) : FinDist (Word n) :=
  μ.map (FinDist.prefMask i.val)

/-- Conditional omission forecast `Q_i(p) = P(X_i = false | X_{<i} = p)` (0 on null prefixes). -/
noncomputable def omitForecast (μ : FinDist (Word n)) (i : Fin n) (p : Word n) : ℝ :=
  if hp : 0 < (pastDist μ i).p p then
    (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).p false
  else 0

lemma omitForecast_nonneg (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    0 ≤ omitForecast μ i p := by
  unfold omitForecast
  split_ifs with hp
  · exact (FinDist.condDist _ _ _ _ hp).nonneg false
  · exact le_rfl

lemma omitForecast_le_one (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    omitForecast μ i p ≤ 1 := by
  unfold omitForecast
  split_ifs with hp
  · exact (FinDist.condDist _ _ _ _ hp).le_one false
  · norm_num

lemma mean_omitForecast (μ : FinDist (Word n)) (i : Fin n) :
    ∑ p : Word n, (pastDist μ i).p p * omitForecast μ i p =
      (μ.map (fun x => x i)).p false := by
  have hterm : ∀ p : Word n,
      (pastDist μ i).p p * omitForecast μ i p =
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) := by
    intro p
    unfold omitForecast
    split_ifs with hp
    · simp only [FinDist.condDist, pastDist]
      exact mul_div_cancel₀ _ hp.ne'
    · have hp0 : (pastDist μ i).p p = 0 :=
        le_antisymm (le_of_not_gt hp) ((pastDist μ i).nonneg p)
      rw [hp0, zero_mul]
      have hle : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) ≤ (pastDist μ i).p p := by
        simp only [FinDist.map, pastDist]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Prod.mk.inj h1).2 h2
        · exact μ.nonneg x
        · exact le_rfl
      linarith [(μ.map (fun x => (x i, FinDist.prefMask i.val x))).nonneg (false, p)]
  simp_rw [hterm, FinDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ p : Word n, (if (x i, FinDist.prefMask i.val x) = (false, p) then μ.p x else 0)
      = ∑ p : Word n, if FinDist.prefMask i.val x = p then (if x i = false then μ.p x else 0) else 0 :=
        Finset.sum_congr rfl fun p _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
    _ = if x i = false then μ.p x else 0 := by simp

lemma e_site_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    e_site μ i = ∑ p : Word n, (pastDist μ i).p p * binEnt (omitForecast μ i p) := by
  unfold e_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (if hp : 0 < (pastDist μ i).p p then
      (pastDist μ i).p p * (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).ent else 0) = _
  split_ifs with hp
  · rw [FinDist.ent_bool]
    simp [omitForecast, hp]
  · have hp0 : (pastDist μ i).p p = 0 := le_antisymm (le_of_not_gt hp) ((pastDist μ i).nonneg p)
    simp [hp0]

lemma u_site_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    u_site μ i = ∑ p₁ : Word n, ∑ p₂ : Word n,
      (pastDist μ i).p p₁ * (pastDist μ i).p p₂ *
        binEnt (omitForecast μ i p₁ * omitForecast μ i p₂) := by
  have h1 : u_site μ i =
      (μ.prod μ).Hcond (fun x => x.1 i || x.2 i)
        (fun x => (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2)) := by
    unfold u_site
    rw [← resampDist_map_ret1 μ, FinDist.Hcond_map]
    rfl
  rw [h1, FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  have hmarg : ∀ p₁ p₂ : Word n,
      ((μ.prod μ).map (fun x => (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2))).p (p₁, p₂) =
        (pastDist μ i).p p₁ * (pastDist μ i).p p₂ := by
    intro p₁ p₂
    simp only [FinDist.map, FinDist.prod, pastDist, Fintype.sum_prod_type]
    have hfac : ∀ a b : Word n,
        (if (FinDist.prefMask i.val a, FinDist.prefMask i.val b) = (p₁, p₂) then μ.p a * μ.p b else 0) =
        (if FinDist.prefMask i.val a = p₁ then μ.p a else 0) *
        (if FinDist.prefMask i.val b = p₂ then μ.p b else 0) := by
      intro a b
      by_cases h1 : FinDist.prefMask i.val a = p₁ <;> by_cases h2 : FinDist.prefMask i.val b = p₂ <;>
        simp [h1, h2]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  have hjoint0 : ∀ p₁ p₂ : Word n,
      ((μ.prod μ).map (fun x => (x.1 i || x.2 i,
        (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2)))).p (false, (p₁, p₂)) =
      (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₁) *
      (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₂) := by
    intro p₁ p₂
    simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
    have hfac : ∀ a b : Word n,
        (if (a i || b i, (FinDist.prefMask i.val a, FinDist.prefMask i.val b)) = (false, (p₁, p₂))
          then μ.p a * μ.p b else 0) =
        (if (a i, FinDist.prefMask i.val a) = (false, p₁) then μ.p a else 0) *
        (if (b i, FinDist.prefMask i.val b) = (false, p₂) then μ.p b else 0) := by
      intro a b
      by_cases h1 : a i = false ∧ FinDist.prefMask i.val a = p₁ <;>
      by_cases h2 : b i = false ∧ FinDist.prefMask i.val b = p₂
      · simp [h1.1, h1.2, h2.1, h2.2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h2 ⟨h.1.2, h.2.2⟩
        simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h1 ⟨h.1.1, h.2.1⟩
        simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h1 ⟨h.1.1, h.2.1⟩
        simp [h1, h2, hnot]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  by_cases hpos : 0 < ((μ.prod μ).map (fun x =>
      (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2))).p (p₁, p₂)
  · simp only [hpos, ↓reduceDIte]
    rw [FinDist.ent_bool]
    have hmul_pos : 0 < (pastDist μ i).p p₁ * (pastDist μ i).p p₂ := by rwa [← hmarg p₁ p₂]
    have hp1 : 0 < (pastDist μ i).p p₁ := by
      by_contra hle
      have h0 : (pastDist μ i).p p₁ = 0 := le_antisymm (le_of_not_gt hle) ((pastDist μ i).nonneg p₁)
      rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
    have hp2 : 0 < (pastDist μ i).p p₂ := by
      by_contra hle
      have h0 : (pastDist μ i).p p₂ = 0 := le_antisymm (le_of_not_gt hle) ((pastDist μ i).nonneg p₂)
      rw [h0, mul_zero] at hmul_pos; exact lt_irrefl 0 hmul_pos
    refine congrArg₂ (· * ·) (hmarg p₁ p₂) (congrArg binEnt ?_)
    simp only [FinDist.condDist, hjoint0 p₁ p₂, hmarg p₁ p₂, omitForecast, hp1, hp2, ↓reduceDIte]
    rw [mul_div_mul_comm]
    rfl
  · simp only [hpos, ↓reduceDIte]
    have h0 : (pastDist μ i).p p₁ * (pastDist μ i).p p₂ = 0 := by
      rw [← hmarg p₁ p₂]
      exact le_antisymm (le_of_not_gt hpos) ((FinDist.map _ _).nonneg _)
    rw [h0, zero_mul]

lemma v_site_le_u_site (μ : FinDist (Word n)) (i : Fin n) :
    v_site μ i ≤ u_site μ i := by
  unfold v_site u_site
  let φ : (Fin n → Fin 4 × Fin 4) → Word n × Word n :=
    fun f => ((extractPasts i f).1, (extractPasts i f).2.1)
  have hcomp : pastRet1 i = fun ω => φ (pastQuad i ω) := funext fun ω => pastRet1_from_pastQuad i ω
  rw [hcomp]
  exact FinDist.Hcond_le_Hcond_comp (resampDist μ) _ (pastQuad i) φ

lemma j_site_le_low (μ : FinDist (Word n)) (i : Fin n) :
    j_site μ i ≤ v_site μ i + 2 * (2 * e_site μ i - u_site μ i) := by
  have hZ_pt : ∀ ω : Quad n,
      ((statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) = (ω.1 i || ω.2.1 i) := by
    intro ω; simp [quadWord, statePair_pairState]
  have hsplit : j_site μ i = v_site μ i +
      (resampDist μ).Hcond (fun ω => quadWord ω i)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) := by
    unfold j_site v_site
    have h := FinDist.Hcond_split_comp (resampDist μ) (fun ω => quadWord ω i)
      (fun p => (statePair p.1).1 || (statePair p.1).2) (pastQuad i)
    simpa only [hZ_pt] using h
  rw [hsplit]
  have hsub : (resampDist μ).Hcond (fun ω => quadWord ω i)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) +
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) :=
    FinDist.Hcond_pair_le (resampDist μ) (fun ω => (quadWord ω i).1)
      (fun ω => (quadWord ω i).2) (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω))
  have hret1_drop : (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
        (fun ω => (ω.1 i || ω.2.1 i, pastRet1 i ω)) := by
    let φ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).1, (extractPasts i p.2).2.1))
    have hcomp : (fun ω : Quad n => (ω.1 i || ω.2.1 i, pastRet1 i ω)) =
        fun ω => φ (ω.1 i || ω.2.1 i, pastQuad i ω) := by
      funext ω; simp only [φ, pastRet1_from_pastQuad]
    rw [hcomp]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ φ
  have hret2_eq_Z : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) =
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) := by
    unfold FinDist.Hcond FinDist.H
    have hsup1 : (resampDist μ).map (fun ω => ((quadWord ω i).2, (ω.1 i || ω.2.1 i, pastQuad i ω))) =
        (resampDist μ).map (fun ω => ((quadWord ω i).2, (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω))) := by
      refine FinDist.map_eq_of_support _ fun ω hω => ?_
      have hcompat := congrFun (resampDist_support_compat μ hω) i
      simp only [bitOr] at hcompat
      simp [hcompat]
    have hsup2 : (resampDist μ).map (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) =
        (resampDist μ).map (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) := by
      refine FinDist.map_eq_of_support _ fun ω hω => ?_
      have hcompat := congrFun (resampDist_support_compat μ hω) i
      simp only [bitOr] at hcompat
      simp [hcompat]
    rw [hsup1, hsup2]
  have hret2_drop : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) := by
    let φ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).2.2.1, (extractPasts i p.2).2.2.2))
    have hcomp : (fun ω : Quad n => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) =
        fun ω => φ (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω) := by
      funext ω; simp only [φ, pastRet2_from_pastQuad]
    rw [hcomp]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ φ
  have hprod_term : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
      (fun p => (p.1 i || p.2 i, (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))) =
      2 * e_site μ i - u_site μ i := by
    have hsplit_p := FinDist.Hcond_split_comp (μ.prod μ)
      (fun p => pairState (p.1 i) (p.2 i))
      (fun s => (statePair s).1 || (statePair s).2)
      (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))
    have hZ_p : ∀ p : Word n × Word n,
        ((statePair (pairState (p.1 i) (p.2 i))).1 || (statePair (pairState (p.1 i) (p.2 i))).2) =
          (p.1 i || p.2 i) := fun p => by simp [statePair_pairState]
    simp only [hZ_p] at hsplit_p
    have hu_p : (μ.prod μ).Hcond (fun p => p.1 i || p.2 i)
        (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) = u_site μ i := by
      unfold u_site
      rw [← resampDist_map_ret1 μ, FinDist.Hcond_map]
      rfl
    have h2e : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
        (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) = 2 * e_site μ i := by
      have heq_s : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
          (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) =
          (μ.prod μ).Hcond (fun p => (p.1 i, p.2 i))
          (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) := by
        unfold FinDist.Hcond
        congr 1
        have h := FinDist.H_eq_of_equiv (μ.prod μ)
          (fun p => ((p.1 i, p.2 i), (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)))
          (Equiv.prodCongr pairStateEquiv (Equiv.refl _))
        simpa [pairStateEquiv] using h
      rw [heq_s]
      unfold FinDist.Hcond FinDist.H e_site
      have hm1 : (μ.prod μ).map (fun p => ((p.1 i, p.2 i),
          (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))) =
          ((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
           (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map
            (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
        ext ⟨⟨b1, b2⟩, ⟨u1, u2⟩⟩
        simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
        have hsum1 : ∑ a1 : Bool, ∑ a2 : Word n, ∑ b1' : Bool, ∑ b2' : Word n,
            (if ((a1, b1'), (a2, b2')) = ((b1, b2), (u1, u2)) then
              (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (a1, a2) then μ.p x else 0) *
              (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b1', b2') then μ.p y else 0)
            else 0) =
            (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (b1, u1) then μ.p x else 0) *
            (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b2, u2) then μ.p y else 0) := by
          have hs : ∀ a1 a2 b1' b2',
              (if ((a1, b1'), (a2, b2')) = ((b1, b2), (u1, u2)) then
                (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (a1, a2) then μ.p x else 0) *
                (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b1', b2') then μ.p y else 0)
              else 0) =
              if a1 = b1 then if a2 = u1 then if b1' = b2 then if b2' = u2 then
                (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (b1, u1) then μ.p x else 0) *
                (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b2, u2) then μ.p y else 0)
              else 0 else 0 else 0 else 0 := by
            intro a1 a2 b1' b2'
            by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = u1 <;>
            by_cases h3 : b1' = b2 <;> by_cases h4 : b2' = u2
            · subst h1; subst h2; subst h3; subst h4; simp
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
          simp_rw [hs]
          simp [Finset.sum_ite_eq']
        rw [hsum1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : x i = b1 ∧ FinDist.prefMask i.val x = u1 <;>
        by_cases h2 : y i = b2 ∧ FinDist.prefMask i.val y = u2
        · simp [h1.1, h1.2, h2.1, h2.2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]; tauto
      have hm2 : (μ.prod μ).map (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) =
          (μ.map (FinDist.prefMask i.val)).prod (μ.map (FinDist.prefMask i.val)) := by
        ext ⟨u1, u2⟩
        simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : FinDist.prefMask i.val x = u1 <;>
        by_cases h2 : FinDist.prefMask i.val y = u2 <;>
          simp [h1, h2]
      let eSwap : ((Bool × Word n) × (Bool × Word n)) ≃ ((Bool × Bool) × (Word n × Word n)) :=
        { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [hm1, hm2]
      have hent_swap : (((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map eSwap).ent =
          ((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).ent :=
        FinDist.ent_map_of_equiv _ eSwap
      change (((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map eSwap).ent - _ = _
      rw [hent_swap, FinDist.ent_prod, FinDist.ent_prod]
      unfold FinDist.Hcond FinDist.H
      ring
    linarith
  have hr1 : (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
      (fun ω => (ω.1 i || ω.2.1 i, pastRet1 i ω)) = 2 * e_site μ i - u_site μ i := by
    rw [← hprod_term, ← resampDist_map_ret1 μ, FinDist.Hcond_map]
    rfl
  have hr2 : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) = 2 * e_site μ i - u_site μ i := by
    rw [← hprod_term, ← resampDist_map_ret2 μ, FinDist.Hcond_map]
    rfl
  linarith

/-- Fiber expansion of `w_site` and `v_site` over `pastQuad i`. -/
lemma w_site_eq_sum_W_table (μ : FinDist (Word n)) (i : Fin n) :
    w_site μ i = ∑ f : Fin n → Fin 4 × Fin 4,
      if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
        ((resampDist μ).map (pastQuad i)).p f *
          W_table (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf)
      else 0 := by
  unfold w_site W_table
  have h1 : ∀ k : Fin 4,
      (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
      ∑ f : Fin n → Fin 4 × Fin 4,
        if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
          ((resampDist μ).map (pastQuad i)).p f *
            (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).H
              (fun p => crossBit k p.1 p.2)
        else 0 := by
    intro k
    rw [FinDist.Hcond_eq_sum_condDist]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · congr 1
      unfold FinDist.H
      congr 1
      ext b
      simp only [FinDist.map, FinDist.condDist]
      have hite_div : ∀ p : Fin 4 × Fin 4,
          (if crossBit k p.1 p.2 = b then
            (∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0) /
              ∑ ω : Quad n, if pastQuad i ω = f then (resampDist μ).p ω else 0
          else 0) =
          (if crossBit k p.1 p.2 = b then
            ∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0
          else 0) /
          ∑ ω : Quad n, if pastQuad i ω = f then (resampDist μ).p ω else 0 := by
        intro p; split_ifs <;> simp
      simp_rw [hite_div, ← Finset.sum_div]
      congr 1
      have hpush : ∀ p : Fin 4 × Fin 4,
          (if crossBit k p.1 p.2 = b then
            ∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0
          else 0) =
          ∑ ω : Quad n, if crossBit k p.1 p.2 = b then
            (if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0)
          else 0 := by
        intro p; split_ifs <;> simp
      simp_rw [hpush]
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun ω _ => ?_
      calc ∑ p : Fin 4 × Fin 4,
            (if crossBit k p.1 p.2 = b then
              (if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0)
            else 0)
          = ∑ p : Fin 4 × Fin 4,
              if quadWord ω i = p then
                (if crossBit k p.1 p.2 = b ∧ pastQuad i ω = f then (resampDist μ).p ω else 0)
              else 0 := Finset.sum_congr rfl fun p _ => by
                simp only [Prod.mk.injEq]; split_ifs <;> first | rfl | (exfalso; tauto)
        _ = if crossBit k (quadWord ω i).1 (quadWord ω i).2 = b ∧ pastQuad i ω = f then
              (resampDist μ).p ω else 0 := by simp
        _ = if (crossBit k (quadWord ω i).1 (quadWord ω i).2, pastQuad i ω) = (b, f) then
              (resampDist μ).p ω else 0 := by simp only [Prod.mk.injEq]
    · rfl
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [← Finset.mul_sum]; ring
  · simp

lemma v_site_eq_sum_binEnt_zero (μ : FinDist (Word n)) (i : Fin n) :
    v_site μ i = ∑ f : Fin n → Fin 4 × Fin 4,
      if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
        ((resampDist μ).map (pastQuad i)).p f *
          binEnt ((FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).p (0, 0))
      else 0 := by
  unfold v_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [FinDist.ent_bool]
    congr 2
    simp only [FinDist.condDist]
    congr 1
    simp only [FinDist.map]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : (resampDist μ).p ω = 0
    · simp [hp]
    · have hpos : 0 < (resampDist μ).p ω := lt_of_le_of_ne ((resampDist μ).nonneg ω) (Ne.symm hp)
      have hcompat := congrFun (resampDist_support_compat μ hpos) i
      simp only [bitOr] at hcompat
      have hiff : (ω.1 i || ω.2.1 i) = false ↔ quadWord ω i = (0, 0) := by
        simp only [quadWord, Prod.mk.injEq, ← pairState_or_eq_false, hcompat, and_self]
      simp only [Prod.mk.injEq, hiff]
  · rfl

lemma condDist_quadWord_compat (μ : FinDist (Word n)) (i : Fin n)
    (f : Fin n → Fin 4 × Fin 4) (hf : 0 < ((resampDist μ).map (pastQuad i)).p f)
    {p : Fin 4 × Fin 4} (hnc : isCompat p.1 p.2 = false) :
    (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).p p = 0 := by
  simp only [FinDist.condDist]
  have hnum : ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) = 0 := by
    simp only [FinDist.map]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · by_contra hne
      have hpos : 0 < (resampDist μ).p ω := lt_of_le_of_ne ((resampDist μ).nonneg ω) (Ne.symm hne)
      have hcompat := congrFun (resampDist_support_compat μ hpos) i
      simp only [bitOr] at hcompat
      have hc : isCompat (quadWord ω i).1 (quadWord ω i).2 = true :=
        (isCompat_pairState _ _ _ _).mpr hcompat
      rw [(Prod.mk.inj h).1] at hc
      rw [hnc] at hc
      exact Bool.false_ne_true hc
    · rfl
  rw [hnum, zero_div]

end Resamp

end C6
