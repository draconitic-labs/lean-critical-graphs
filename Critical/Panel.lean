module

public import Critical.Prune
public import Mathlib.Data.Fintype.EquivFin

/-!
# A bipartite graph with a specified first layer

Every coloring with r colors must repeat a color on this layer.
On deleting any vertex, the identity coloring of the first layer
extends. The value assigned to a deleted vertex is immaterial.
-/

@[expose] public section
noncomputable section

namespace Bipartization
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {r n : ℕ}

structure Panel (r : ℕ) (V : Type) where
  root : Fin r → V
  inj : Function.Injective root
  edge : V → V → Prop
  side : V → Fin 2
  zero : ∀ i, side (root i) = 0
  cross : ∀ x y, edge x y → side x ≠ side y
  force : ∀ f : V → Fin r, Function.Injective (f ∘ root) →
    (∀ x y, edge x y → f x ≠ f y) → False
  drop : ∀ v, ∃ f : V → Fin r, (∀ i, f (root i) = i) ∧
    ∀ x y, x ≠ v → y ≠ v → edge x y → f x ≠ f y

theorem all_but (f : Fin r → Fin r) (hf : Function.Injective f)
    (z : Fin r) (j : Fin r) (h : ∀ i, i ≠ j → f i ≠ z) : z = f j := by
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf z
  have : i = j := Classical.byContradiction fun e ↦ h i e hi
  exact hi.symm.trans (congrArg f this)

namespace Panel

variable (P : Panel r V) (e : V ≃ Fin n)

def arc (x y : V) : Prop :=
  P.edge x y ∨ ∃ i j, i ≠ j ∧ x = P.root i ∧ y = P.root j

def graph : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y ↦ P.arc (e.symm x) (e.symm y)

theorem joined {x y : V} (h : P.arc x y) : (P.graph e).Adj (e x) (e y) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  rw [e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨e.injective.ne ?_, Or.inl h⟩
  rcases h with h | ⟨i,j,ne,rfl,rfl⟩
  · exact fun eq ↦ P.cross x y h (congrArg P.side eq)
  exact P.inj.ne ne

theorem not_colorable : ¬ (P.graph e).Colorable r := by
  rintro ⟨c⟩
  apply P.force (fun x ↦ c (e x))
  · intro i j h
    by_contra ne
    exact c.valid (P.joined e (Or.inr ⟨i,j,ne,rfl,rfl⟩)) h
  exact fun x y h ↦ c.valid (P.joined e (Or.inl h))

theorem punctures : Punctures (P.graph e) r := by
  intro v
  obtain ⟨f,hroot,hf⟩ := P.drop (e.symm v)
  have valid (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v)
      (h : P.arc (e.symm x) (e.symm y)) : f (e.symm x) ≠ f (e.symm y) := by
    rcases h with h | ⟨i,j,ne,hx,hy⟩
    · exact hf _ _ (e.symm.injective.ne hx) (e.symm.injective.ne hy) h
    rw [hx,hy,hroot,hroot]
    exact ne
  refine ⟨fun x ↦ f (e.symm x), fun x y hx hy adj ↦ ?_⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,h|h⟩
  · exact valid x y hx hy h
  exact (valid y x hy hx h).symm

end Panel
end Bipartization
