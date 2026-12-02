module

public import Mathlib

/-!
# Counterexample to the Version B parity conjecture for OOOOOOB

Source: Generalizing OOOOOOB, Conjecture 2.2. https://doi.org/10.47443/dml.2026.142
-/

@[expose] public section

namespace Arxiv.«2605.23213».Conj22

/-- `MoveB G H`: `H` is obtained from `G` by one move of Version B: either remove a single token
from some pile, or remove one token from each pile (piles that become empty disappear).
Positions of the game are multisets of positive pile sizes. The relation is also defined on multisets
containing `0`, but the theorem starts from positive piles and moves keep them positive. -/
def MoveB (G H : Multiset ℕ) : Prop :=
  (∃ p ∈ G, 0 < p ∧ H = (G.erase p) + (if p = 1 then 0 else {p - 1})) ∨
  (G ≠ 0 ∧ H = (G.map (fun x => x - 1)).filter (fun x => 0 < x))

/-- `P` is the set of previous-player-win positions: a position is in `P` iff every option has an
option in `P` (the terminal empty position is in `P`). Since every move decreases the number of
tokens, on multisets of positive piles there is exactly one such set. -/
def IsPSetB (P : Set (Multiset ℕ)) : Prop :=
  ∀ G, G ∈ P ↔ ∀ H, MoveB G H → ∃ J, MoveB H J ∧ J ∈ P

/-- Conjecture 2.2 of Danai, Ellis and Thanatipanonda is false at n = 7. Empty piles disappear. -/
theorem conjecture_2_2_false :
    ¬ ∀ (P : Set (Multiset ℕ)) (_ : IsPSetB P) (n : ℕ) (_ : 3 ≤ n)
    (G₁ G₂ : Multiset ℕ)
    (_ : ∀ p ∈ G₁, 1 ≤ p ∧ p ≤ n) (_ : ∀ p ∈ G₂, 1 ≤ p ∧ p ≤ n)
    (_ : 2 * n - 4 ≤ G₁.count n) (_ : 2 * n - 4 ≤ G₂.count n)
    (_ : ∀ i, 1 ≤ i → i < n → G₁.count i % 2 = G₂.count i % 2),
    (G₁ ∈ P ↔ G₂ ∈ P) := by
  sorry

end Arxiv.«2605.23213».Conj22
