module

public import Critical.Base
public import Mathlib.Order.Minimal
public import Mathlib.Order.WellFounded

/-!
# Reducing a vertex-critical graph to a critical graph of the same order
-/

@[expose] public section
noncomputable section

namespace Bipartization
open SimpleGraph
open scoped Classical

variable {V : Type} {G H : SimpleGraph V} {r : ℕ}

def Punctures (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ v, ∃ f : V → Fin r, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y

theorem Punctures.mono (h : Punctures G r) (le : H ≤ G) : Punctures H r := by
  intro v
  obtain ⟨f,hf⟩ := h v
  exact ⟨f,fun x y hx hy e ↦ hf x y hx hy (le e)⟩

theorem Punctures.more [Nonempty V] (h : Punctures G r) : G.Colorable (r+1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨f,hf⟩ := h v
  let c : V → Fin (r+1) := fun x ↦ if x = v then Fin.last r else (f x).castSucc
  refine ⟨Coloring.mk c ?_⟩
  intro x y e
  have e' := e.ne
  unfold c
  split_ifs with hx hy hy
  · exact (e' (hx.trans hy.symm)).elim
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · exact fun eq ↦ hf x y hx hy e (Fin.castSucc_injective r eq)

theorem Punctures.critical [Nonempty V] (p : Punctures G r)
    (h : Minimal (fun K : SimpleGraph V ↦ ¬K.Colorable r) G) : Critical G r := by
  refine ⟨chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨p.more,h.1⟩,?_⟩
  intro H hH
  by_cases hs : ∀ v, v ∈ H.verts
  · have hh : H.spanningCoe.Colorable r := by
      by_contra hn
      have e := h.2 hn H.spanningCoe_le
      exact hH.not_ge ⟨fun v _ ↦ hs v, fun _ _ a ↦ e (Subgraph.top_adj.mp a)⟩
    obtain ⟨c⟩ := hh
    exact ⟨Coloring.mk (fun v ↦ c v.val) (fun {x y} hx ↦
      c.valid (show H.spanningCoe.Adj x.val y.val from hx))⟩
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  obtain ⟨f,hf⟩ := p v
  have ne (x : H.verts) : x.val ≠ v := by
    intro h
    exact hv (h ▸ x.property)
  exact ⟨Coloring.mk (fun x ↦ f x.val) (fun {x y} hxy ↦
    hf _ _ (ne x) (ne y) (H.coe_adj_sub _ _ hxy))⟩

theorem extract [Finite V] [Nonempty V] (p : Punctures G r) (h : ¬G.Colorable r) :
    ∃ H ≤ G, Critical H r := by
  obtain ⟨H,le,hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun K : SimpleGraph V ↦ ¬K.Colorable r) G h
  exact ⟨H,le,(p.mono le).critical hm⟩

end Bipartization
