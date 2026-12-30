module

public import Critical.Panel
public import Critical.Paint

/-!
# One graph for all the target chromatic numbers

Use k colors on the side containing the roots, cycling through them
on the roots. Reserve the last color for the opposite side. Only
root pairs in the same residue class can be monochromatic.
-/

@[expose] public section
noncomputable section
namespace Bipartization.Panel
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {r n k : ℕ} (P : Panel r V) (e : V ≃ Fin n)

def label (hk : 0 < k) (x : V) : Fin k :=
  if h : ∃ i, P.root i = x then
    ⟨h.choose.val % k,Nat.mod_lt _ hk⟩
  else ⟨0,hk⟩

theorem label_root (hk : 0 < k) (i : Fin r) :
    (P.label hk (P.root i)).val = i.val % k := by
  have h : ∃ j, P.root j = P.root i := ⟨i,rfl⟩
  unfold label
  rw [dite_eq_left h]
  exact congrArg (fun j : Fin r ↦ j.val % k) (P.inj h.choose_spec)

def shade (hk : 0 < k) (x : V) : Fin (k+1) :=
  if P.side x = 0 then (P.label hk x).castSucc else Fin.last k

theorem different (hk : 0 < k) (x y : V) (h : P.edge x y) :
    P.shade hk x ≠ P.shade hk y := by
  have hn := P.cross x y h
  unfold shade
  split_ifs <;> first | exact Fin.castSucc_ne_last _ | exact (Fin.castSucc_ne_last _).symm | omega

def conflicts (r k : ℕ) : Finset (Sym2 (Fin r)) :=
  (⊤ : SimpleGraph (Fin r)).edgeFinset \ (turanGraph r k).edgeFinset

def pairs (k : ℕ) : Finset (Sym2 (Fin n)) :=
  (conflicts r k).image (Sym2.map (e ∘ P.root))

theorem pairs_size (k : ℕ) : (P.pairs e k).card ≤ cost r k := by
  apply card_image_le.trans
  have sub : (turanGraph r k).edgeFinset ⊆ (⊤ : SimpleGraph (Fin r)).edgeFinset :=
    edgeFinset_subset_edgeFinset.mpr le_top
  unfold conflicts
  rw [card_sdiff_of_subset sub,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  exact le_rfl

theorem same_color (hk : 0 < k) {x y : Fin n} (a : P.arc (e.symm x) (e.symm y))
    (same : P.shade hk (e.symm x) = P.shade hk (e.symm y)) : s(x,y) ∈ P.pairs e k := by
  rcases a with a | ⟨i,j,ne,hx,hy⟩
  · exact (P.different hk _ _ a same).elim
  rw [hx,hy,shade,shade,P.zero,P.zero,ite_eq_left rfl,ite_eq_left rfl] at same
  have h := congrArg Fin.val (Fin.castSucc_injective k same)
  rw [label_root,label_root] at h
  refine mem_image.mpr ⟨s(i,j),mem_sdiff.mpr ⟨mem_edgeFinset.mpr ne,?_⟩,?_⟩
  · exact fun adj ↦ (show i.val % k ≠ j.val % k from mem_edgeFinset.mp adj) h
  simp only [Sym2.map_mk,Function.comp_apply,← hx,← hy,e.apply_symm_apply]

theorem deletion (H : SimpleGraph (Fin n)) (le : H ≤ P.graph e) (k : ℕ) (hk : 0 < k) :
    ∃ F, Deletion (k+1) H F ∧ F.card ≤ cost r k := by
  let F := (P.pairs e k).filter fun d ↦ d ∈ H.edgeSet
  refine ⟨F,⟨fun _ h ↦ (mem_filter.mp h).2,?_⟩,
    (card_filter_le _ _).trans (P.pairs_size e k)⟩
  refine ⟨Coloring.mk (fun x ↦ P.shade hk (e.symm x)) ?_⟩
  intro x y adj same
  obtain ⟨h,hd⟩ := deleteEdges_adj.mp adj
  apply hd
  refine mem_filter.mpr ⟨?_,h⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp (le h) with ⟨_,a|a⟩
  · exact P.same_color e hk a same
  rw [Sym2.eq_swap]
  exact P.same_color e hk a same.symm

theorem attain [Fintype V] (P : Panel r V) (sz : Fintype.card V = n) (hn : 0 < n) :
    ∃ H : SimpleGraph (Fin n), Critical H r ∧
      ∀ k > 0, ∃ F, Deletion (k+1) H F ∧ F.card ≤ cost r k := by
  let e := Fintype.equivFinOfCardEq sz
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨H,le,hH⟩ := extract (P.punctures e) (P.not_colorable e)
  exact ⟨H,hH,P.deletion e H le⟩

end Bipartization.Panel
