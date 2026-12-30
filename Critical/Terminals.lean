module

public import Critical.Prepend
public import Mathlib.Data.Fintype.Sum

/-!
# A smaller family with two terminal vertices

Fix a first label z and a nonempty set of s other labels t(j).
The singleton lists on the right force terminal u to use z, and
force terminal v to use one of the t(j). The s two-element lists
{z,t(j)} rule out all these possibilities.
-/

@[expose] public section
namespace Bipartization.Terminals

variable {r s : ℕ}

abbrev Space (r s : ℕ) := (Fin r ⊕ Bool) ⊕ (Fin r ⊕ Fin s)
def a (s : ℕ) (i : Fin r) : Space r s := .inl (.inl i)
def u : Space r s := .inl (.inr false)
def v : Space r s := .inl (.inr true)
def b (s : ℕ) (i : Fin r) : Space r s := .inr (.inl i)
def c (r : ℕ) (j : Fin s) : Space r s := .inr (.inr j)

def z (hr : 3 ≤ r) : Fin r := ⟨0,by omega⟩
def t (hs : s < r) (j : Fin s) : Fin r := ⟨j.val+1,by omega⟩

theorem nonzero (hr : 3 ≤ r) (hs : s < r) (j : Fin s) : t hs j ≠ z hr := by
  simp [t,z]

theorem unique (hs : s < r) : Function.Injective (t hs) := by
  intro i j h
  simpa [t,Fin.ext_iff] using h

inductive Link (hr : 3 ≤ r) (hs : s < r) : Space r s → Space r s → Prop where
  | ab (i j : Fin r) (h : i ≠ j) : Link hr hs (a s i) (b s j)
  | ub (i : Fin r) (h : i ≠ z hr) : Link hr hs u (b s i)
  | vb (i : Fin r) (h : i ∉ Set.range (t hs)) : Link hr hs v (b s i)
  | ac (i : Fin r) (j : Fin s) (h : i ≠ z hr) (h' : i ≠ t hs j) :
      Link hr hs (a s i) (c r j)
  | uc (j : Fin s) : Link hr hs u (c r j)
  | vc (j : Fin s) : Link hr hs v (c r j)

def side : Space r s → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

theorem force (hr : 3 ≤ r) (hs : s < r)
    (f : Space r s → Fin r) (hf : Function.Injective (f ∘ a s))
    (proper : ∀ x y, Link hr hs x y → f x ≠ f y) : False := by
  have eq (j : Fin r) : f (b s j) = f (a s j) :=
    all_but _ hf _ _ (fun i h ↦ proper _ _ (.ab i j h))
  have hu : f u = f (a s (z hr)) := by
    refine all_but _ hf _ _ fun i h ↦ ?_
    have ne := (proper _ _ (.ub i h)).symm
    rwa [eq] at ne
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf (f v)
  have mem : i ∈ Set.range (t hs) := by
    by_contra bad
    exact proper _ _ (.vb i bad) (hi.symm.trans (eq i).symm)
  obtain ⟨j,rfl⟩ := mem
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hf (f (c r j))
  by_cases h : k = z hr
  · subst k
    exact proper _ _ (.uc j) (hu.trans hk)
  by_cases ht : k = t hs j
  · subst k
    exact proper _ _ (.vc j) (hi.symm.trans hk)
  exact proper _ _ (.ac k j h ht) hk

theorem size (r s : ℕ) : Fintype.card (Space r s) = 2*r+2+s := by
  simp only [Space,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  omega

end Bipartization.Terminals
