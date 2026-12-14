/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6

/-!
# Proved Solution

Provides the complete, unconditional, kernel-verified Lean 4 proof of
`union_closed_39_100` matching `Challenge.lean` identically.
-/

@[expose] public section

/-- **Theorem 1.1 (Union-Closed Sets Conjecture Lower Bound).**
For every finite union-closed family `F` of finite sets containing at least one
nonempty set, some element `x` belongs to at least `39 / 100` of the sets in `F`. -/
theorem union_closed_39_100
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (39 : ℝ) / 100 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  C6.union_closed_39_100 F hclosed hne
