/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6.LowEntropy
public import C6.CertData0
public import C6.CertData1
public import C6.CertData2
public import C6.CertData3
public import C6.CertData4
public import C6.CertData5

/-!
# Main Theorem: Union-Closed Sets Conjecture Lower Bound ($C_6 \ge 39/100$)

Assembles the elementary low-entropy cutoff (`C6.LowEntropy`) and the six pure-kernel
band certificates (`C6.CertData0` .. `C6.CertData5`) into the global word entropy
inequality `(3 + 1/2000) H(X) ≤ H(U₁₁) + 2 H(Z)`, and applies it directly to the
uniform distribution on any finite union-closed family `F` to prove `union_closed_39_100`.
-/

@[expose] public section

open scoped BigOperators

namespace C6

private lemma hbHi_61_100_le : hbHi 61 100 * 1000 ≤ 670 * ((100 * UNIT : ℕ) : ℤ) := by
  decide

private lemma binEnt_61_100_le : binEnt ((61 : ℝ) / 100) ≤ (670 : ℝ) / 1000 := by
  have h1 := binEnt_le_hbHi (x := 61) (n := 100) (by decide) (by decide)
  have h2 : (hbHi 61 100 : ℝ) * 1000 ≤ 670 * ((100 * UNIT : ℕ) : ℝ) := by
    exact_mod_cast hbHi_61_100_le
  have hden : (0 : ℝ) < ((100 * UNIT : ℕ) : ℝ) := by norm_num [UNIT]
  have h3 : (hbHi 61 100 : ℝ) / ((100 * UNIT : ℕ) : ℝ) ≤ (670 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 1000)]
    linarith
  exact le_trans (by simpa [Nat.cast_mul] using h1) h3

/-- Global single-site score bound: whenever `P(X_i = false) ≥ 61/100`,
`(1/2000) * e_i ≤ S_i` across the entire entropy range `[0, h(61/100)]`. -/
theorem site_score_ge {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : (61 : ℝ) / 100 ≤ (μ.map (fun x => x i)).p false) :
    (1 : ℝ) / 2000 * e_site μ i ≤ S_site μ i := by
  have hm_le : (μ.map (fun x => x i)).p false ≤ 1 := by
    have hsum := (μ.map (fun x => x i)).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    linarith [(μ.map (fun x => x i)).nonneg true]
  have he_le_bin : e_site μ i ≤ binEnt ((μ.map (fun x => x i)).p false) := by
    unfold e_site
    calc μ.Hcond (fun x => x i) (FinDist.prefMask i.val)
        ≤ μ.H (fun x => x i) := FinDist.Hcond_le_H μ _ _
      _ = binEnt ((μ.map (fun x => x i)).p false) := FinDist.ent_bool _
  have hbin_le : binEnt ((μ.map (fun x => x i)).p false) ≤ binEnt ((61 : ℝ) / 100) :=
    binEnt_antitoneOn_half ⟨by norm_num, by norm_num⟩ ⟨by linarith, hm_le⟩ hm
  have he_hi : e_site μ i ≤ (670 : ℝ) / 1000 :=
    (he_le_bin.trans hbin_le).trans binEnt_61_100_le
  by_cases h0 : e_site μ i ≤ (12 : ℝ) / 1000
  · exact low_entropy_site_bound μ i hm h0
  · by_cases h1 : e_site μ i ≤ (28 : ℝ) / 1000
    · exact Band0.band0_bound μ i hm (le_of_not_ge h0) h1
    · by_cases h2 : e_site μ i ≤ (65 : ℝ) / 1000
      · exact Band1.band1_bound μ i hm (le_of_not_ge h1) h2
      · by_cases h3 : e_site μ i ≤ (140 : ℝ) / 1000
        · exact Band2.band2_bound μ i hm (le_of_not_ge h2) h3
        · by_cases h4 : e_site μ i ≤ (260 : ℝ) / 1000
          · exact Band3.band3_bound μ i hm (le_of_not_ge h3) h4
          · by_cases h5 : e_site μ i ≤ (430 : ℝ) / 1000
            · exact Band4.band4_bound μ i hm (le_of_not_ge h4) h5
            · exact Band5.band5_bound μ i hm (le_of_not_ge h5) he_hi

/-- Global word entropy inequality: for any law `μ` on `{false, true}^n` whose coordinate
omission probabilities are all `≥ 61/100`,
`(3 + 1/2000) * H(X) ≤ H(U₁₁) + 2 * H(Z)`. -/
theorem word_entropy_bound {n : ℕ} (μ : FinDist (Word n))
    (hm : ∀ i : Fin n, (61 : ℝ) / 100 ≤ (μ.map (fun x => x i)).p false) :
    (3 + (1 : ℝ) / 2000) * μ.ent ≤
      (resampDist μ).H (crossUnion 0) + 2 * (unionDist μ).ent := by
  have hsum_e : ∑ i : Fin n, e_site μ i = μ.ent := by
    have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
    simpa [e_site, FinDist.H, FinDist.map_id] using h.symm
  have hsum_ge : (1 : ℝ) / 2000 * μ.ent ≤ ∑ i : Fin n, S_site μ i := by
    rw [← hsum_e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => site_score_ge μ i (hm i)
  linarith [resamp_sum_S_le μ]

/-- **Main Theorem (`C_6 ≥ 39/100`)**:
For every finite union-closed family `F` of finite sets containing at least one nonempty set,
some element `x` belongs to at least `39/100` of the sets in `F`. -/
theorem union_closed_39_100
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (39 : ℝ) / 100 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  by_cases hcard : F.card ≤ 1
  · rcases hne with ⟨A, hAF, x, hxA⟩
    refine ⟨x, ?_⟩
    have hmem : A ∈ F.filter (fun B => x ∈ B) := Finset.mem_filter.mpr ⟨hAF, hxA⟩
    have h1 : 1 ≤ (F.filter (fun B => x ∈ B)).card := Finset.card_pos.mpr ⟨A, hmem⟩
    have hF1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hfilt1 : (1 : ℝ) ≤ ((F.filter (fun B => x ∈ B)).card : ℝ) := by exact_mod_cast h1
    linarith
  · have hcard2 : 2 ≤ F.card := by omega
    by_contra hno
    push Not at hno
    -- Ground universe `U` of all elements appearing in sets of `F`.
    let U : Finset α := F.biUnion id
    let n : ℕ := Fintype.card {x // x ∈ U}
    let e : Fin n ≃ {x // x ∈ U} := (Fintype.equivFin {x // x ∈ U}).symm
    let enc : Finset α → Word n := fun A i => decide ((e i).val ∈ A)
    have henc_inj : Set.InjOn enc (F : Set (Finset α)) := by
      intro A hA B hB hab
      ext x
      constructor
      · intro hxA
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mp hxA
      · intro hxB
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mpr hxB
    have henc_union : ∀ A B : Finset α, bitOr (enc A) (enc B) = enc (A ∪ B) := by
      intro A B
      funext i
      simp [bitOr, enc, Finset.mem_union]
    let S : Finset (Word n) := F.image enc
    have hS_card : S.card = F.card := Finset.card_image_of_injOn henc_inj
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_closed : ∀ w₁ ∈ S, ∀ w₂ ∈ S, bitOr w₁ w₂ ∈ S := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨B, hB, rfl⟩
      rw [henc_union]
      exact Finset.mem_image.mpr ⟨A ∪ B, hclosed A hA B hB, rfl⟩
    -- Uniform distribution `μ` directly on the encoded family `S`.
    let μ : FinDist (Word n) :=
      { p := fun w => if w ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
        nonneg := fun w => by split_ifs <;> positivity
        sum_eq_one := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          exact mul_one_div_cancel hS_pos.ne' }
    have hμ_ent : μ.ent = Real.log (S.card : ℝ) := by
      unfold FinDist.ent
      have hterm : ∀ w : Word n,
          Real.negMulLog (μ.p w) = if w ∈ S then Real.log (S.card : ℝ) / (S.card : ℝ) else 0 := by
        intro w
        dsimp only [μ]
        split_ifs
        · rw [Real.negMulLog, one_div, Real.log_inv]
          ring
        · simp
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hS_pos.ne']
    have hμ_omission : ∀ i : Fin n, (61 : ℝ) / 100 ≤ (μ.map (fun w => w i)).p false := by
      intro i
      let x : α := (e i).val
      have htrue_set : S.filter (fun w => w i = true) = (F.filter (fun A => x ∈ A)).image enc := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hAF, rfl⟩, hwi⟩
          refine ⟨A, ⟨hAF, ?_⟩, rfl⟩
          simpa [enc, x] using hwi
        · rintro ⟨A, ⟨hAF, hxA⟩, rfl⟩
          refine ⟨⟨A, hAF, rfl⟩, ?_⟩
          simpa [enc, x] using hxA
      have htrue_card : (S.filter (fun w => w i = true)).card = (F.filter (fun A => x ∈ A)).card := by
        rw [htrue_set]
        exact Finset.card_image_of_injOn (henc_inj.mono (by intro A hA; exact (Finset.mem_filter.mp hA).1))
      have hptrue : (μ.map (fun w => w i)).p true =
          ((F.filter (fun A => x ∈ A)).card : ℝ) / (F.card : ℝ) := by
        simp only [FinDist.map, μ]
        have hrew : ∀ w : Word n,
            (if w i = true then (if w ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) else 0) =
            if w ∈ S.filter (fun w => w i = true) then (1 : ℝ) / (S.card : ℝ) else 0 := by
          intro w
          simp only [Finset.mem_filter]
          by_cases hwS : w ∈ S <;> by_cases hwi : w i = true <;> simp [hwS, hwi]
        simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          htrue_card, hS_card]
        ring
      have hlt_39 : (μ.map (fun w => w i)).p true < (39 : ℝ) / 100 := by
        rw [hptrue, div_lt_iff₀ (by exact_mod_cast (by omega : 0 < F.card))]
        linarith [hno x]
      have hsum_bool : (μ.map (fun w => w i)).p false + (μ.map (fun w => w i)).p true = 1 := by
        have h := (μ.map (fun w => w i)).sum_eq_one
        rw [Fintype.sum_bool] at h
        linarith
      linarith
    have hunion_supp : ∀ w : Word n, w ∉ S → (unionDist μ).p w = 0 := by
      intro w hwS
      rw [unionDist_p]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hxy
      · by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · exfalso; exact hwS (hxy ▸ hS_closed x hx y hy)
          · simp [μ, hy]
        · simp [μ, hx]
      · rfl
    have hcross_supp : ∀ w : Word n, w ∉ S → ((resampDist μ).map (crossUnion 0)).p w = 0 := by
      intro w hwS
      simp only [FinDist.map, crossUnion]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hω : bitOr ω.1 ω.2.2.1 = w
      · simp only [hω, ↓reduceIte]
        by_cases h1 : ω.1 ∈ S
        · by_cases h3 : ω.2.2.1 ∈ S
          · exfalso; exact hwS (hω ▸ hS_closed ω.1 h1 ω.2.2.1 h3)
          · simp [resampDist, μ, h3]
        · simp [resampDist, μ, h1]
      · simp [hω]
    have hH_union : (unionDist μ).ent ≤ Real.log (S.card : ℝ) :=
      FinDist.ent_le_log_card (unionDist μ) S hS_ne hunion_supp
    have hH_cross : (resampDist μ).H (crossUnion 0) ≤ Real.log (S.card : ℝ) :=
      FinDist.ent_le_log_card ((resampDist μ).map (crossUnion 0)) S hS_ne hcross_supp
    have hmain := word_entropy_bound μ hμ_omission
    rw [hμ_ent] at hmain
    have hlog_pos : 0 < Real.log (S.card : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
    linarith

end C6
