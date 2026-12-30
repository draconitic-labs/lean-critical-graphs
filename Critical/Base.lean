module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Edge deletions in critical graphs

The color parameter r is one less than the required chromatic number.
All subgraphs, including non-induced ones, enter the definition.
-/

@[expose] public section
noncomputable section

namespace Bipartization
open SimpleGraph Finset
open scoped Classical

variable {V : Type}

def Critical (G : SimpleGraph V) (r : ℕ) : Prop :=
  G.chromaticNumber = (r : ℕ∞) + 1 ∧
  ∀ H : G.Subgraph, H < ⊤ → H.coe.Colorable r

def Deletion (q : ℕ) (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ (G.deleteEdges (F : Set (Sym2 V))).Colorable q

def counts (r n q : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))),
    Critical G r ∧ Deletion q G F ∧ F.card = m}

def endpoints (F : Finset (Sym2 V)) : Finset V := F.biUnion Sym2.toFinset

theorem ends_size (F : Finset (Sym2 V)) : (endpoints F).card ≤ 2 * F.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e ∈ F, 2 := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [mul_comm]

theorem ends {x y : V} {F : Finset (Sym2 V)} (h : s(x,y) ∈ F) :
    x ∈ endpoints F ∧ y ∈ endpoints F := by
  constructor
  · exact mem_biUnion.mpr ⟨_,h, by simp [Sym2.toFinset_mk_eq]⟩
  · exact mem_biUnion.mpr ⟨_,h, by simp [Sym2.toFinset_mk_eq]⟩

variable {G : SimpleGraph V} {r : ℕ}

theorem Critical.avoid (h : Critical G r) (hr : 0 < r) (S : Finset V)
    (small : ∃ x : V, x ∉ S) :
    ∃ f : V → Fin r, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  obtain ⟨u,hu⟩ := small
  let H := (⊤ : G.Subgraph).induce (S : Set V)
  have hH : H < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e ↦ hu ?_
    change u ∈ H.verts
    rw [e]
    exact Set.mem_univ _
  obtain ⟨c⟩ := h.2 H hH
  let f : V → Fin r := fun x ↦ if hx : x ∈ S then c ⟨x,hx⟩ else ⟨0,hr⟩
  refine ⟨f,fun x hx y hy hxy ↦ ?_⟩
  simp only [f,dite_eq_left hx,dite_eq_left hy]
  exact c.valid (show H.coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ from ⟨hx,hy,hxy⟩)

end Bipartization
