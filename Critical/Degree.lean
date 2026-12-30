module

public import Critical.Lower
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

/-!
# Charging a color palette to the sum of degrees

If a set cannot be colored with a−1 colors, peel off vertices of
degree below a−1. At least a vertices survive. When the whole
graph has no isolates, the peeled vertices contribute at least one
each to the original degree sum.
-/

@[expose] public section
noncomputable section
namespace Bipartization.Degree
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {H : SimpleGraph V} {S : Finset V} {d : ℕ}

def Fits (H : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < d) ∧
    ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y

theorem fits_large (h : S.card ≤ d) : Fits H S d := by
  let e := Fintype.equivFin (↥S)
  let f : V → ℕ := fun x ↦ if hx : x ∈ S then (e ⟨x,hx⟩).val else 0
  refine ⟨f,fun x hx ↦ ?_,fun x hx y hy adj eq ↦ ?_⟩
  · simp only [f,dite_eq_left hx]
    exact (e ⟨x,hx⟩).isLt.trans_le (by rwa [Fintype.card_coe])
  · simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
    exact adj.ne (congrArg Subtype.val (e.injective (Fin.ext eq)))

variable [Fintype V] [DecidableRel H.Adj]

theorem restore {v : V} (low : H.degree v < d) (h : Fits H (S.erase v) d) :
    Fits H S d := by
  obtain ⟨f,hf,proper⟩ := h
  have small : ((H.neighborFinset v).image f).card < (range d).card := by
    rw [card_range]
    exact card_image_le.trans_lt low
  obtain ⟨j,hj,free⟩ := exists_mem_notMem_of_card_lt_card small
  have miss (x : V) (hx : H.Adj v x) : f x ≠ j := fun e ↦
    free (mem_image.mpr ⟨x,(H.mem_neighborFinset v x).mpr hx,e⟩)
  refine ⟨fun x ↦ if x = v then j else f x,fun x hx ↦ ?_,fun x hx y hy adj ↦ ?_⟩
  · change (if x = v then j else f x) < d
    split
    · exact mem_range.mp hj
    next ne => exact hf x (mem_erase.mpr ⟨ne,hx⟩)
  change (if x = v then j else f x) ≠ (if y = v then j else f y)
  split_ifs with a b b
  · exact (adj.ne (a.trans b.symm)).elim
  · exact (miss y (a ▸ adj)).symm
  · exact miss x (b ▸ adj.symm)
  exact proper x (mem_erase.mpr ⟨a,hx⟩) y (mem_erase.mpr ⟨b,hy⟩) adj

theorem charge (nz : ∀ x, 1 ≤ H.degree x) (h : ¬Fits H S d) :
    (d+1)^2 + S.card ≤ 2*(d+1) + ∑ x ∈ S, H.degree x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases low : ∃ v ∈ S, H.degree v < d
    · obtain ⟨v,hv,hd⟩ := low
      have bound := ih (S.erase v) (erase_ssubset hv) (fun u ↦ h (restore hd u))
      have := card_erase_add_one hv
      have eq := add_sum_erase S (fun x ↦ H.degree x) hv
      have := nz v
      omega
    have dg : S.card * d ≤ ∑ x ∈ S, H.degree x := by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := S) (f := fun _ ↦ d) (g := fun x ↦ H.degree x)
          fun x hx ↦ le_of_not_gt fun he ↦ low ⟨x,hx,he⟩)
    have sz : d < S.card := lt_of_not_ge fun l ↦ h (fits_large l)
    by_cases hd : d = 0
    · have bound : S.card ≤ ∑ x ∈ S, H.degree x := by
        simpa using (sum_le_sum (s := S) (f := fun _ ↦ 1) (g := fun x ↦ H.degree x) fun x _ ↦ nz x)
      simp only [hd]
      omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    nlinarith only [dg, Nat.mul_le_mul_right m (show m+1+1 ≤ S.card from sz)]

theorem palette (nz : ∀ x, 1 ≤ H.degree x) (S : Finset V) :
    ∃ a, Fits H S a ∧ a^2 + S.card ≤ 2*a + ∑ x ∈ S, H.degree x := by
  have ex : ∃ a, Fits H S a := ⟨S.card,fits_large le_rfl⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases eq : Nat.find ex with
  | zero =>
    have bound : S.card ≤ ∑ x ∈ S, H.degree x := by
      simpa using (sum_le_sum (s := S) (f := fun _ ↦ 1) (g := fun x ↦ H.degree x) fun x _ ↦ nz x)
    simpa using bound
  | succ d => exact charge nz (Nat.find_min ex (by omega))

end Bipartization.Degree
