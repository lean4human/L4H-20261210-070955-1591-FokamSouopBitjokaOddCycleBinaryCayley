import Mathlib

open Finset SimpleGraph
open scoped symmDiff

/-- The consecutive residues starting at i, with offsets less than l. -/
def oddCycleInterval {m : ℕ} (i : ZMod m) (l : ℕ) : Finset (ZMod m) :=
  (range l).image fun j : ℕ => i + (j : ZMod m)

/-- The graph admits an isometric embedding into a binary Cayley graph of dimension k. -/
def oddCycleAdmitsBinaryEmbedding {α : Type*} (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ (S : Set (Fin k → ZMod 2)) (f : α ↪ (Fin k → ZMod 2)),
    ∀ x y, (SimpleGraph.addCayley S).edist (f x) (f y) = G.edist x y

/-- The least dimension admitting such an embedding. -/
noncomputable def oddCycleBinaryMinDimension {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {k | oddCycleAdmitsBinaryEmbedding G k}

/-- Fokam Souop and Bitjoka, arXiv:2607.07939v1, §4, Conjecture 1. -/
def wishpool_target_prop : Prop :=
  (∀ (m : ℕ), Odd m → ∀ X : Finset (ZMod m), X.Nonempty → (∃ j : ZMod m, j ∉ X) →
    ∃ i : ZMod m, ∃ l : ℕ, l ≤ m ∧
      (oddCycleInterval i l ∆ X).card <
        min (oddCycleInterval i l).card (m - (oddCycleInterval i l).card)) ∧
  (∀ (m : ℕ), 3 ≤ m → Odd m → oddCycleBinaryMinDimension (cycleGraph m) = m - 1)
