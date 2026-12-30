module

public import Critical.Paint

/-!
# Lower bound and the equality case

The endpoint argument applies whenever the endpoints can be colored
with r colors. At equality the deleted edges have distinct pairs of
endpoint colors, and the graph on the unused pairs is a Turán graph.
-/

@[expose] public section
noncomputable section
namespace Bipartization
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r k : ℕ} {F : Finset (Sym2 V)}

theorem count (F : Finset (Sym2 V)) (f : V → Fin r) :
    r.choose 2 ≤ (remaining F f).edgeFinset.card + (F.image (Sym2.map f)).card := by
  unfold remaining
  rw [edgeFinset_deleteEdges]
  have h := card_le_card_sdiff_add_card (s := (⊤ : SimpleGraph (Fin r)).edgeFinset)
    (t := F.image (Sym2.map f))
  rwa [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at h

theorem lower_of_coloring (crit : Critical G r) (del : Deletion (k+1) G F)
    {f : V → Fin r} (good : GoodOn G F f) : cost r k ≤ F.card := by
  have le := (free crit del good).card_edgeFinset_le
  rw [Fintype.card_fin] at le
  have size : (F.image (Sym2.map f)).card ≤ F.card := card_image_le
  have := count F f
  unfold cost
  omega

theorem equality (hk : 0 < k) (crit : Critical G r) (del : Deletion (k+1) G F)
    (ht : F.card = cost r k) {f : V → Fin r} (good : GoodOn G F f) :
    Set.InjOn (Sym2.map f) (F : Set (Sym2 V)) ∧
    Nonempty (remaining F f ≃g turanGraph r k) := by
  have cf := free crit del good
  have le := cf.card_edgeFinset_le
  rw [Fintype.card_fin] at le
  have size : (F.image (Sym2.map f)).card ≤ F.card := card_image_le
  have top : turanNumber r k ≤ r.choose 2 := by
    simpa only [Fintype.card_fin] using (turanGraph r k).card_edgeFinset_le_card_choose_two
  have ct := count F f
  unfold cost at ht
  refine ⟨card_image_iff.mp (by omega),?_⟩
  have ext : (remaining F f).IsTuranMaximal k := by
    refine ⟨cf,?_⟩
    intro H inst h
    have bound := h.card_edgeFinset_le
    rw [Fintype.card_fin] at bound
    omega
  have iso := (isTuranMaximal_iff_nonempty_iso_turanGraph hk).mp ext
  rwa [Fintype.card_fin] at iso

theorem lower [Fintype V] (hr : 0 < r) (n : 2 * cost r k ≤ Fintype.card V + 1)
    (critical : Critical G r) (del : Deletion (k+1) G F) :
    cost r k ≤ F.card := by
  by_contra! h
  have lt : (endpoints F).card < (univ : Finset V).card := by
    rw [card_univ]
    have := ends_size F
    omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨f,hf⟩ := critical.avoid hr (endpoints F) ⟨u,hu⟩
  exact h.not_ge (lower_of_coloring critical del (f := f) hf)

end Bipartization
