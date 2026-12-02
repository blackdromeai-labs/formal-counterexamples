module

public import Mathlib

/-!
# The triangular prism and a domination-packing conjecture (proof)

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

end Arxiv.«2606.29199»

end

open SimpleGraph

def prism : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun u v : Fin 6 => u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3)

instance prismDec : DecidableRel prism.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3) ∨
    (v.val / 3 = u.val / 3 ∨ v.val % 3 = u.val % 3))))

lemma prism_regular : prism.IsRegularOfDegree 3 := by
  unfold IsRegularOfDegree; decide

lemma prism_clawfree : Arxiv.«2606.29199».ClawFree prism := by
  unfold Arxiv.«2606.29199».ClawFree
  intro v a b c; revert a b c; fin_cases v <;> decide

lemma altpath : ∀ u v : Fin 6, prism.Adj u v → ∃ a b : Fin 6,
    prism.Adj u a ∧ prism.Adj a b ∧ prism.Adj b v ∧
    s(u, a) ≠ s(u, v) ∧ s(a, b) ≠ s(u, v) ∧ s(b, v) ≠ s(u, v) := by
  decide

lemma prism_bridgeless : Arxiv.«2606.29199».Bridgeless prism := by
  intro u v h
  obtain ⟨a, b, h1, h2, h3, n1, n2, n3⟩ := altpath u v h
  have e1 : (prism.deleteEdges {s(u, v)}).Adj u a := by
    rw [deleteEdges_adj]; exact ⟨h1, n1⟩
  have e2 : (prism.deleteEdges {s(u, v)}).Adj a b := by
    rw [deleteEdges_adj]; exact ⟨h2, n2⟩
  have e3 : (prism.deleteEdges {s(u, v)}).Adj b v := by
    rw [deleteEdges_adj]; exact ⟨h3, n3⟩
  have hr : (prism.deleteEdges {s(u, v)}).Reachable u v :=
    e1.reachable.trans (e2.reachable.trans e3.reachable)
  rw [isBridge_iff]; intro hb; exact hb hr

lemma dom_aux : ∀ S : Finset (Fin 6), S.card ≤ 1 →
    ∃ v : Fin 6, v ∉ S ∧ ∀ u ∈ S, ¬ prism.Adj u v := by
  decide

lemma pack_aux : ∀ S : Finset (Fin 6), 2 ≤ S.card →
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (prism.Adj u v ∨ ∃ w, prism.Adj u w ∧ prism.Adj w v) := by
  decide

lemma prism_dom : 2 ≤ Arxiv.«2606.29199».dominationNumber prism := by
  unfold Arxiv.«2606.29199».dominationNumber
  have hne : ({k : ℕ | ∃ S : Finset (Fin 6), S.card = k ∧
      Arxiv.«2606.29199».IsDominatingSet prism S}).Nonempty :=
    ⟨6, Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩
  apply le_csInf hne
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨v, hv, hn⟩ := dom_aux S (by omega)
  rcases hS v with h | ⟨u, hu, hadj⟩
  · exact hv h
  · exact hn u hu hadj

lemma prism_pack : Arxiv.«2606.29199».packingNumber prism ≤ 1 := by
  unfold Arxiv.«2606.29199».packingNumber
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp [Arxiv.«2606.29199».IsPacking]⟩
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨u, hu, v, hv, huv, h⟩ := pack_aux S (by omega)
  have := hS u hu v hv huv
  rcases h with h | ⟨w, hw⟩
  · exact this.1 h
  · exact this.2 w hw

public section

namespace Arxiv.«2606.29199»

/-- Conjecture 7 of Gutiérrez and Paul, arXiv:2606.29199, is false as stated. The triangular prism has domination number 2 and packing number 1. -/
theorem conjecture_7_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ClawFree G → Bridgeless G →
    4 * dominationNumber G ≤ 5 * packingNumber G := by
  intro h
  have := h (Fin 6) prism prism_regular prism_clawfree prism_bridgeless
  have := prism_dom
  have := prism_pack
  omega

end Arxiv.«2606.29199»
