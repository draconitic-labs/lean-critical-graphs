module

public import Critical.Base
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Reusing several colors at once

Color just the endpoints of the deleted edges with r colors. Remove
from the complete graph on those colors every pair appearing on a
deleted edge. A clique of q remaining colors would extend this partial
coloring to one of the entire graph.
-/

@[expose] public section
noncomputable section
namespace Bipartization
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r q : ℕ} {F : Finset (Sym2 V)}

/-- The second index is one less than the number of colors after deletion. -/
def cost (r k : ℕ) := r.choose 2 - turanNumber r k

@[simp] theorem cost_one (r : ℕ) : cost r 1 = r.choose 2 := by
  have h : (turanGraph r 1).edgeFinset = ∅ :=
    edgeFinset_eq_empty.mpr turanGraph_one
  simp [cost,turanNumber,h]

def remaining (F : Finset (Sym2 V)) (f : V → Fin r) : SimpleGraph (Fin r) :=
  (⊤ : SimpleGraph (Fin r)).deleteEdges (F.image (Sym2.map f) : Set (Sym2 (Fin r)))

def GoodOn (G : SimpleGraph V) (F : Finset (Sym2 V)) (f : V → Fin r) : Prop :=
  ∀ x ∈ endpoints F, ∀ y ∈ endpoints F, G.Adj x y → f x ≠ f y

theorem free (crit : Critical G r) (del : Deletion q G F)
    {f : V → Fin r} (good : GoodOn G F f) : (remaining F f).CliqueFree q := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin]
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨c⟩ := del.2
  let keep (x : V) := x ∈ endpoints F ∧ f x ∉ Set.range (fun i ↦ g i)
  apply (chromaticNumber_eq_iff_colorable_not_colorable.mp crit.1).2
  refine ⟨Coloring.mk (fun x ↦ if keep x then f x else g (c x)) ?_⟩
  intro x y adj
  split_ifs with hx hy hy
  · exact good x hx.1 y hy.1 adj
  · exact fun e ↦ hx.2 ⟨_,e.symm⟩
  · exact fun e ↦ hy.2 ⟨_,e⟩
  intro eq
  have same : c x = c y := g.injective eq
  have edge : s(x,y) ∈ F := by
    by_contra h
    exact c.valid (deleteEdges_adj.mpr ⟨adj,h⟩) same
  obtain ⟨ax,ay⟩ := ends edge
  obtain ⟨i,hi⟩ : f x ∈ Set.range (fun i ↦ g i) :=
    Classical.byContradiction fun a ↦ hx ⟨ax,a⟩
  obtain ⟨j,hj⟩ : f y ∈ Set.range (fun i ↦ g i) :=
    Classical.byContradiction fun a ↦ hy ⟨ay,a⟩
  have ne : i ≠ j := fun h ↦ good x ax y ay adj
    (hi.symm.trans ((congrArg (fun t ↦ g t) h).trans hj))
  have h := g.toHom.map_adj (show (completeGraph (Fin q)).Adj i j from ne)
  apply (deleteEdges_adj.mp h).2
  refine mem_image.mpr ⟨_,edge,?_⟩
  change Sym2.map f s(x,y) = s(g i,g j)
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk hi.symm hj.symm

end Bipartization
