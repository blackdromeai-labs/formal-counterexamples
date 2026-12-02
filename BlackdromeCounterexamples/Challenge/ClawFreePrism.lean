module

public import Mathlib

/-!
# The triangular prism and a domination-packing conjecture

Source: Improved Domination-Packing Bounds in Claw-Free Cubic Graphs and Unit Disk Graphs, Conjecture 7. https://arxiv.org/abs/2606.29199v1
-/

@[expose] public section

namespace Arxiv.«2606.29199»

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- `S` is a dominating set of `G`: every vertex is in `S` or adjacent to a vertex of `S`. -/
def IsDominatingSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `S` is a packing of `G`: its vertices are pairwise at distance at least `3`, i.e. no two
distinct vertices of `S` are equal, adjacent, or have a common neighbour. -/
def IsPacking (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)

/-- The domination number $\gamma(G)$. -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsDominatingSet G S}

/-- The packing number $\rho(G)$: the maximum size of a set of vertices pairwise at
distance at least `3`. -/
noncomputable def packingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsPacking G S}

/-- `G` is claw-free: no vertex has three pairwise non-adjacent neighbours. -/
def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- `G` is bridgeless: no edge is a bridge. -/
def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → ¬ G.IsBridge s(u, v)

/-- Conjecture 7 of Gutiérrez and Paul, arXiv:2606.29199, is false as stated. The triangular prism has domination number 2 and packing number 1. -/
theorem conjecture_7_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ClawFree G → Bridgeless G →
    4 * dominationNumber G ≤ 5 * packingNumber G := by
  sorry

end Arxiv.«2606.29199»
