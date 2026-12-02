module

public import Mathlib

/-!
# Counterexample to Ku's Conjecture 5.4 on toric boards (proof)

Source: Monochromatic k in a row, Conjecture 5.4. https://arxiv.org/abs/2606.12880v1
-/

@[expose] public section

namespace Arxiv.«2606.12880»

/-- The directions of the $k$-lines of the toric board $(\mathbb{Z}/k\mathbb{Z})^2$: the nonzero
vectors in $\{-1,0,1\}^2$, as in Definition 2.2 of the source. -/
def IsDirection (k : ℕ) (d : ZMod k × ZMod k) : Prop :=
  ∃ a b : ℤ, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (a ≠ 0 ∨ b ≠ 0) ∧
    d = ((a : ZMod k), (b : ZMod k))

/-- A $k$-line of the toric board $(\mathbb{Z}/k\mathbb{Z})^2$: a set
$\{p, p + d, \dots, p + (k-1) d\}$ with $d \in \{-1,0,1\}^2 \setminus \{0\}$. -/
def IsLine (k : ℕ) (L : Finset (ZMod k × ZMod k)) : Prop :=
  ∃ p d : ZMod k × ZMod k, IsDirection k d ∧
    L = (Finset.range k).image (fun i : ℕ => p + i • d)

/-- A set $A$ of the toric board meets every $k$-line in at least two points. -/
def MeetsEveryLineAtLeastTwice (k : ℕ) (A : Finset (ZMod k × ZMod k)) : Prop :=
  ∀ L : Finset (ZMod k × ZMod k), IsLine k L → 2 ≤ (L ∩ A).card

end Arxiv.«2606.12880»

end

def witness : Finset (ZMod 6 × ZMod 6) :=
  {(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 4), (2, 0), (2, 3), (3, 2), (3, 5),
    (4, 0), (4, 2), (5, 4), (5, 5)}

theorem witness_meets : ∀ p : ZMod 6 × ZMod 6,
    ∀ d ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)] :
      List (ZMod 6 × ZMod 6)),
    2 ≤ ((Finset.range 6).image (fun i : ℕ => p + i • d) ∩ witness).card := by
  decide +kernel

public section

namespace Arxiv.«2606.12880»

/-- Conjecture 5.4 of Ku, arXiv:2606.12880, is false. The counterexample is at k = 6: a 14-point set meets every toric line at least twice. -/
theorem conjecture_5_4_false :
    ¬ ∀ k : ℕ, 0 < k → 3 ∣ k →
    ¬ ∃ A : Finset (ZMod k × ZMod k), A.card ≤ 2 * k + 2 ∧ MeetsEveryLineAtLeastTwice k A := by
  intro h
  refine h 6 (by norm_num) (by norm_num) ⟨witness, by decide, ?_⟩
  rintro L ⟨p, d, ⟨a, b, ha1, ha2, hb1, hb2, hab, rfl⟩, rfl⟩
  refine witness_meets p _ ?_
  interval_cases a <;> interval_cases b <;> revert hab <;> decide

end Arxiv.«2606.12880»
