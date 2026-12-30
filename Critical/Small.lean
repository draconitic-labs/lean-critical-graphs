module

public import Critical.Palette

/-!
# The first admissible order

At order r+1 the critical graph has to be complete. All target colors
can be used on it, unlike the first layer of our larger construction.
-/

@[expose] public section
noncomputable section
namespace Bipartization

open SimpleGraph Finset
open scoped Classical

variable {r q : ℕ}

theorem at_first {G : SimpleGraph (Fin (r+1))} (h : Critical G r) : G = ⊤ := by
  apply eq_top_of_chromaticNumber_eq_card
  simpa only [Fintype.card_fin,Nat.cast_add_one] using h.1

theorem complete (hr : 0 < r) : Critical (⊤ : SimpleGraph (Fin (r+1))) r := by
  have p : Punctures (⊤ : SimpleGraph (Fin (r+1))) r := by
    intro v
    let f (x : Fin (r+1)) : Fin r :=
      ⟨if x.val < v.val then x.val else x.val-1,by split <;> omega⟩
    refine ⟨f,fun x y hx hy adj eq ↦ adj.ne ?_⟩
    have h := congrArg Fin.val eq
    simp only [f] at h
    split_ifs at h <;> omega
  have h : (⊤ : SimpleGraph (Fin (r+1))).chromaticNumber = (r : ℕ∞)+1 := by
    rw [chromaticNumber_top,Fintype.card_fin,Nat.cast_add_one]
  obtain ⟨G,_,hG⟩ := extract p (chromaticNumber_eq_iff_colorable_not_colorable.mp h).2
  rwa [at_first hG] at hG

theorem first_minimum (hr : 0 < r) (hq : 0 < q) :
    IsLeast (counts r (r+1) q) (cost (r+1) q) := by
  let F := Panel.conflicts (r+1) q
  constructor
  · refine ⟨⊤,F,complete hr,⟨?_,?_⟩,?_⟩
    · exact fun _ h ↦ mem_edgeFinset.mp (mem_sdiff.mp h).1
    · refine ⟨Coloring.mk (fun i ↦ (⟨i.val % q,Nat.mod_lt _ hq⟩ : Fin q)) ?_⟩
      intro i j a eq
      obtain ⟨adj,notMem⟩ := deleteEdges_adj.mp a
      apply notMem
      refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr adj,fun h ↦ ?_⟩
      exact (show i.val % q ≠ j.val % q from mem_edgeFinset.mp h) (congrArg Fin.val eq)
    · unfold F Panel.conflicts
      rw [card_sdiff_of_subset (edgeFinset_subset_edgeFinset.mpr le_top),
        card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
      rfl
  · rintro d ⟨G,E,hG,hE,rfl⟩
    rw [at_first hG] at hE
    have h := (hE.2.cliqueFree (Nat.lt_succ_self q)).card_edgeFinset_le
    rw [edgeFinset_deleteEdges,card_sdiff_of_subset (fun e he ↦ mem_edgeFinset.mpr (hE.1 he)),
      card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at h
    unfold cost
    omega

theorem four : IsLeast (counts 3 4 2) 2 := by
  have h := first_minimum (r := 3) (q := 2) (by decide) (by decide)
  rw [cost,turanNumber_two] at h
  exact h

end Bipartization
