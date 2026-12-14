module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Solution

/-!
Independent top-level check stated using only Mathlib types (`Finset`, `ℝ`, `Finset.card`,
`Finset.filter`), with no custom definitions from `C6`.
-/

@[expose] public section

theorem verified_union_closed_39_100 :
    ∀ {α : Type*} [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : α, (39 : ℝ) / 100 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  @union_closed_39_100

#check @verified_union_closed_39_100
#print axioms verified_union_closed_39_100
