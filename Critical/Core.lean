module

public import Critical.Split

/-!
# Three layers and a terminal vertex

We specify only forward edges here. The graph construction in
`Panel` symmetrizes them and adds the first clique.
-/

@[expose] public section
namespace Bipartization.Split

variable {r s : ℕ}
abbrev Core (r s : ℕ) := Fin r ⊕ (Middle r s ⊕ Option (Fin r))

def a (s : ℕ) (i : Fin r) : Core r s := .inl i
def b (u : Middle r s) : Core r s := .inr (.inl u)
def c (s : ℕ) (j : Fin r) : Core r s := .inr (.inr (some j))
def tip : Core r s := .inr (.inr none)

inductive Link (hr : 3 ≤ r) (hs : s ≤ r) : Core r s → Core r s → Prop where
  | first (i : Fin r) (u : Middle r s) (h : i ≠ tag hs u) : Link hr hs (a s i) (b u)
  | second (i j : Fin r) (h : i ≠ j) : Link hr hs (b (pick hr s i j)) (c s j)
  | last (j : Fin r) : Link hr hs (c s j) tip

def side : Core r s → Fin 2 :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun z ↦ z.elim 1 (fun _ ↦ 0)))

theorem cross (hr : 3 ≤ r) (hs : s ≤ r) (x y : Core r s) (h : Link hr hs x y) :
    side x ≠ side y := by
  cases h with
  | first => exact zero_ne_one
  | second => exact one_ne_zero
  | last => exact zero_ne_one

theorem force (hr : 3 ≤ r) (hs : s ≤ r) (f : Core r s → Fin r)
    (hf : Function.Injective (f ∘ a s)) (proper : ∀ x y, Link hr hs x y → f x ≠ f y) :
    False := by
  have mid (u : Middle r s) : f (b u) = f (a s (tag hs u)) :=
    all_but _ hf _ _ (fun i h ↦ proper _ _ (.first i u h))
  have lastColor (j : Fin r) : f (c s j) = f (a s j) := by
    refine all_but _ hf _ _ (fun i h ↦ ?_)
    have hn := proper _ _ (.second i j h)
    rwa [mid,tag_pick] at hn
  obtain ⟨j,h⟩ := Finite.surjective_of_injective hf (f tip)
  exact proper _ _ (.last j) ((lastColor j).trans h)

theorem size (r s : ℕ) : Fintype.card (Core r s) = 3*r+s+1 := by
  simp only [Core,Middle,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  omega

end Bipartization.Split
