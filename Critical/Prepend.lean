module

public import Critical.Panel

/-!
# Prepending a full layer

Each old root sees all but one of the new roots. In a coloring with
distinct colors on the new roots, the only possible colors of the old
roots copy those of the new ones, in order.
-/

@[expose] public section
noncomputable section
namespace Bipartization

variable {V : Type} {r : ℕ}

def other (hr : 3 ≤ r) (i : Fin r) : Fin r :=
  ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩

theorem other_ne (hr : 3 ≤ r) (i : Fin r) : other hr i ≠ i := by
  simp only [other,ne_eq,Fin.ext_iff]
  split <;> omega

def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem flip_inj : Function.Injective flip := by
  intro a b h
  unfold flip at h
  split_ifs at h <;> omega

namespace Panel
variable (P : Panel r V)

inductive Next : Fin r ⊕ V → Fin r ⊕ V → Prop where
  | link (i j : Fin r) (h : i ≠ j) : Next (.inl i) (.inr (P.root j))
  | old (x y : V) (h : P.edge x y) : Next (.inr x) (.inr y)

def newSide : Fin r ⊕ V → Fin 2 := Sum.elim (fun _ ↦ 0) (flip ∘ P.side)

theorem next_cross (x y : Fin r ⊕ V) (h : P.Next x y) :
    P.newSide x ≠ P.newSide y := by
  cases h with
  | link i j h => simp [newSide,P.zero,flip]
  | old x y h => exact flip_inj.ne (P.cross x y h)

theorem next_force (f : Fin r ⊕ V → Fin r) (hin : Function.Injective (f ∘ Sum.inl))
    (proper : ∀ x y, P.Next x y → f x ≠ f y) : False := by
  have eq (j : Fin r) : f (.inr (P.root j)) = f (.inl j) :=
    all_but _ hin _ j (fun i ne ↦ proper _ _ (.link i j ne))
  apply P.force (f ∘ Sum.inr)
  · intro i j h
    exact hin ((eq i).symm.trans (h.trans (eq j)))
  exact fun x y h ↦ proper _ _ (.old x y h)

theorem next_drop (hr : 3 ≤ r) (v : Fin r ⊕ V) :
    ∃ f : Fin r ⊕ V → Fin r, (∀ i, f (.inl i) = i) ∧
      ∀ x y, x ≠ v → y ≠ v → P.Next x y → f x ≠ f y := by
  cases v with
  | inl d =>
    let c : V → Fin r := fun x ↦ if P.side x = 0 then d else other hr d
    refine ⟨Sum.elim id c,fun _ ↦ rfl, fun x y hx _ h ↦ ?_⟩
    cases h with
    | link i j h =>
      have e : i ≠ d := fun e ↦ hx (congrArg Sum.inl e)
      simpa only [Sum.elim_inl,Sum.elim_inr,id_eq,c,P.zero,ite_true] using e
    | old x y h =>
      have z := P.cross x y h
      have hn := other_ne hr d
      change c x ≠ c y
      unfold c
      split_ifs <;> first | exact hn | exact hn.symm | omega
  | inr d =>
    obtain ⟨f,hf,proper⟩ := P.drop d
    refine ⟨Sum.elim id f,fun _ ↦ rfl, fun x y hx hy h ↦ ?_⟩
    cases h with
    | link i j h =>
      change i ≠ f (P.root j)
      rwa [hf]
    | old x y h =>
      exact proper x y (fun e ↦ hx (congrArg Sum.inr e))
        (fun e ↦ hy (congrArg Sum.inr e)) h

def prepend (hr : 3 ≤ r) : Panel r (Fin r ⊕ V) where
  root := Sum.inl
  inj := Sum.inl_injective
  edge := P.Next
  side := P.newSide
  zero := fun _ ↦ rfl
  cross := P.next_cross
  force := P.next_force
  drop := P.next_drop hr

end Panel
end Bipartization
