module

public import Critical.Prepend
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-!
# Splitting a layer

For a repeated label i, the extra copy supplies the constraint at
`other hr i` and the original supplies all the other constraints.
Each copy must be needed by at least one vertex of the next layer.
-/

@[expose] public section
namespace Bipartization.Split

variable {r s : ℕ}

abbrev Middle (r s : ℕ) := Fin r ⊕ Fin s

def tag (hs : s ≤ r) : Middle r s → Fin r := Sum.elim id (Fin.castLE hs)

def pick (hr : 3 ≤ r) (s : ℕ) (i j : Fin r) : Middle r s :=
  if h : i.val < s then
    if j = other hr i then .inr ⟨i.val,h⟩ else .inl i
  else .inl i

@[simp] theorem tag_pick (hr : 3 ≤ r) (hs : s ≤ r) (i j : Fin r) :
    tag hs (pick hr s i j) = i := by
  unfold pick
  split_ifs <;> rfl

theorem served (hr : 3 ≤ r) (hs : s ≤ r) (u : Middle r s) :
    ∃ j, tag hs u ≠ j ∧ pick hr s (tag hs u) j = u := by
  cases u with
  | inl i =>
    let j : Fin r := ⟨if i.val = 2 then 1 else 2,by split <;> omega⟩
    have hj : i ≠ j := by
      simp only [ne_eq,Fin.ext_iff,j]
      split <;> omega
    have hn : j ≠ other hr i := by
      rw [ne_eq,Fin.ext_iff]
      change (if i.val = 2 then 1 else 2 : ℕ) ≠ (if i.val = 0 then 1 else 0)
      split_ifs <;> omega
    refine ⟨j,hj,?_⟩
    change pick hr s i j = Sum.inl i
    simp [pick,hn]
  | inr x =>
    let i := x.castLE hs
    refine ⟨other hr i,(other_ne hr i).symm,?_⟩
    change pick hr s i (other hr i) = Sum.inr x
    have h : i.val < s := x.isLt
    rw [pick,dite_eq_left h,ite_eq_left rfl]
    rfl

end Bipartization.Split
