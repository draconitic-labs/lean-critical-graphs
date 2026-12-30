module

public import Critical.Core

/-!
# Extending the root coloring after deletion

If a middle copy disappears, its child j can take the missing parent's
color. This frees j for the tip.
-/

@[expose] public section
namespace Bipartization.Split

variable {r s : ℕ}

def colors (B : Middle r s → Fin r) (C : Fin r → Fin r) (d : Fin r) :
    Core r s → Fin r :=
  Sum.elim id (Sum.elim B (fun z ↦ z.elim d C))

theorem drop (hr : 3 ≤ r) (hs : s ≤ r) (v : Core r s) :
    ∃ f : Core r s → Fin r, (∀ i, f (a s i) = i) ∧
      ∀ x y, x ≠ v → y ≠ v → Link hr hs x y → f x ≠ f y := by
  rcases v with d | (u | (_ | d))
  · refine ⟨colors (fun _ ↦ d) (fun _ ↦ other hr d) d,fun _ ↦ rfl,
      fun x y hx _ h ↦ ?_⟩
    cases h with
    | first i v h => exact fun e ↦ hx (congrArg (a s) (show i = d from e))
    | second => exact (other_ne hr d).symm
    | last => exact other_ne hr d
  · obtain ⟨j,hj,pj⟩ := served hr hs u
    let C (k : Fin r) := if k = j then tag hs u else k
    refine ⟨colors (tag hs) C j,fun _ ↦ rfl,fun x y hx _ h ↦ ?_⟩
    cases h with
    | first i v h => exact h
    | second i k h =>
      change tag hs (pick hr s i k) ≠ C k
      rw [tag_pick]
      by_cases eq : k = j
      · subst k
        simp only [C,ite_true]
        intro same
        apply hx
        change b (pick hr s i j) = b u
        rw [same,pj]
      simpa only [C,ite_eq_right eq] using h
    | last k =>
      change C k ≠ j
      unfold C
      split
      · exact hj
      assumption
  · refine ⟨colors (tag hs) id ⟨0,by omega⟩,fun _ ↦ rfl,fun x y _ hy h ↦ ?_⟩
    cases h with
    | first i v h => exact h
    | second i j h =>
      change tag hs (pick hr s i j) ≠ j
      rwa [tag_pick]
    | last => exact (hy rfl).elim
  · refine ⟨colors (tag hs) id d,fun _ ↦ rfl,fun x y hx _ h ↦ ?_⟩
    cases h with
    | first i v h => exact h
    | second i j h =>
      change tag hs (pick hr s i j) ≠ j
      rwa [tag_pick]
    | last j => exact fun e ↦ hx (congrArg (c s) (show j = d from e))

def panel (hr : 3 ≤ r) (hs : s ≤ r) : Panel r (Core r s) where
  root := a s
  inj := Sum.inl_injective
  edge := Link hr hs
  side := side
  zero := fun _ ↦ rfl
  cross := cross hr hs
  force := force hr hs
  drop := drop hr hs

end Bipartization.Split
