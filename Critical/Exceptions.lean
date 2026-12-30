module

public import Critical.Terminals

/-!
# Colorings of the punctured two-terminal graphs

Removing a singleton frees a common label for both terminals.
Removing a pair allows the terminals to take precisely that pair.
-/

@[expose] public section
namespace Bipartization.Terminals

variable {r s : ℕ}

def paint (x y : Fin r) (B : Fin r → Fin r) (C : Fin s → Fin r) : Space r s → Fin r :=
  Sum.elim (Sum.elim id (fun h ↦ if h then y else x)) (Sum.elim B C)

theorem drop (hr : 3 ≤ r) (hs : s < r) (pos : 0 < s) (w : Space r s) :
    ∃ f : Space r s → Fin r, (∀ i, f (a s i) = i) ∧
      ∀ x y, x ≠ w → y ≠ w → Link hr hs x y → f x ≠ f y := by
  rcases w with (d | (_ | _)) | (d | j)
  · refine ⟨paint (other hr d) (other hr d) (fun _ ↦ d) (fun _ ↦ d),
      fun _ ↦ rfl,fun x y hx _ h ↦ ?_⟩
    cases h with
    | ab i j h => exact fun e ↦ hx (congrArg (a s) (show i = d from e))
    | ac i j h h' => exact fun e ↦ hx (congrArg (a s) (show i = d from e))
    | _ => exact other_ne hr d
  · let j : Fin s := ⟨0,pos⟩
    refine ⟨paint (z hr) (t hs j) id (fun _ ↦ z hr),
      fun _ ↦ rfl,fun x y hx _ h ↦ ?_⟩
    cases h with
    | ab i j h => exact h
    | ub => exact (hx rfl).elim
    | vb i h => exact fun e ↦ h ⟨j,e⟩
    | ac i l h h' => exact h
    | uc => exact (hx rfl).elim
    | vc => exact nonzero hr hs j
  · refine ⟨paint (z hr) (z hr) id (t hs),fun _ ↦ rfl,fun x y hx _ h ↦ ?_⟩
    cases h with
    | ab i j h => exact h
    | ub i h => exact h.symm
    | vb => exact (hx rfl).elim
    | ac i j h h' => exact h'
    | uc j => exact (nonzero hr hs j).symm
    | vc => exact (hx rfl).elim
  · let C (j : Fin s) := if d = z hr then t hs j else z hr
    have good (j : Fin s) : d ≠ C j := by
      unfold C
      split
      next eq => rw [eq]; exact (nonzero hr hs j).symm
      assumption
    refine ⟨paint d d id C,fun _ ↦ rfl,fun x y _ hy h ↦ ?_⟩
    cases h with
    | ab i j h => exact h
    | ub i h => exact fun e ↦ hy (congrArg (b s) (show d = i from e).symm)
    | vb i h => exact fun e ↦ hy (congrArg (b s) (show d = i from e).symm)
    | ac i j h h' =>
      change i ≠ C j
      unfold C
      split <;> assumption
    | uc j => exact good j
    | vc j => exact good j
  · refine ⟨paint (z hr) (t hs j) id (t hs),fun _ ↦ rfl,fun x y _ hy h ↦ ?_⟩
    cases h with
    | ab i l h => exact h
    | ub i h => exact h.symm
    | vb i h => exact fun e ↦ h ⟨j,e⟩
    | ac i l h h' => exact h'
    | uc l => exact (nonzero hr hs l).symm
    | vc l => exact fun e ↦ hy (congrArg (c r) (unique hs (show t hs j = t hs l from e)).symm)

def panel (hr : 3 ≤ r) (hs : s < r) (pos : 0 < s) : Panel r (Space r s) where
  root := a s
  inj := fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)
  edge := Link hr hs
  side := side
  zero := fun _ ↦ rfl
  cross := by intro x y h; cases h <;> exact zero_ne_one
  force := force hr hs
  drop := drop hr hs pos

end Bipartization.Terminals
