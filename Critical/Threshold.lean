module

public import Critical.Degree
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# What if the deleted edges cover every vertex?

Charge each color class of the surviving graph separately. The sum
of the palette sizes must be at least the chromatic number of the
original graph. Cauchy–Schwarz then bounds the order of a possible
exception to the Turán lower bound.
-/

@[expose] public section
noncomputable section
namespace Bipartization.Degree
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] {r q k : ℕ} {G H : SimpleGraph V} {F : Finset (Sym2 V)}

def fiber (c : V → Fin q) (i : Fin q) := univ.filter fun x ↦ c x = i

theorem join (crit : Critical G r) (c : V → Fin q)
    (within : ∀ x y, G.Adj x y → c x = c y → H.Adj x y)
    (a : Fin q → ℕ) (good : ∀ i, Fits H (fiber c i) (a i)) :
    r+1 ≤ ∑ i, a i := by
  choose f small prop using good
  have own (x : V) : x ∈ fiber c (c x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  let g : V → (Σ i, Fin (a i)) := fun x ↦ ⟨c x,f (c x) x,small _ x (own x)⟩
  have valid : ∀ {x y}, G.Adj x y → g x ≠ g y := by
    intro x y adj eq
    have same : c x = c y := congrArg Sigma.fst eq
    have num : f (c x) x = f (c y) y :=
      congrArg (fun p : Σ i, Fin (a i) ↦ p.2.val) eq
    rw [← same] at num
    exact prop _ x (own x) y (mem_filter.mpr ⟨mem_univ _,same.symm⟩)
      (within x y adj same) num
  have color := (Coloring.mk g valid).colorable
  simp only [Fintype.card_sigma,Fintype.card_fin] at color
  by_contra! h
  exact (chromaticNumber_eq_iff_colorable_not_colorable.mp crit.1).2
    (Colorable.mono (by omega) color)

theorem sum_bound [DecidableRel H.Adj] (crit : Critical G r) (c : V → Fin q)
    (within : ∀ x y, G.Adj x y → c x = c y → H.Adj x y)
    (nz : ∀ x, 1 ≤ H.degree x) (hq : q ≤ r+1) :
    (r+1)^2 + q * Fintype.card V ≤ 2*q*(r+1) + 2*q*H.edgeFinset.card := by
  choose a ha h using fun i ↦ palette nz (fiber c i)
  have total := join crit c within a ha
  have energy := sum_le_sum (s := univ) (fun i _ ↦ h i)
  have size : ∑ i, (fiber c i).card = Fintype.card V := by
    simpa [fiber] using sum_fiberwise univ c (fun _ ↦ (1 : ℕ))
  have deg : ∑ i, ∑ x ∈ fiber c i, H.degree x = 2 * H.edgeFinset.card := by
    rw [← sum_degrees_eq_twice_card_edges]
    exact sum_fiberwise univ c (fun x ↦ H.degree x)
  rw [sum_add_distrib,sum_add_distrib,size,deg,← mul_sum] at energy
  have sq : (∑ i, a i)^2 ≤ q * ∑ i, (a i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℕ)) a
  have mono : (r+1)^2 + 2*q*(∑ i, a i) ≤ (∑ i, a i)^2 + 2*q*(r+1) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le total
    rw [hu]
    nlinarith [Nat.mul_le_mul_right u hq]
  nlinarith only [mono,sq,Nat.mul_le_mul_left q energy]

theorem covered [DecidableRel H.Adj] (eq : H.edgeSet = (F : Set (Sym2 V)))
    (hr : 0 < r) (crit : Critical G r) (del : Deletion (k+1) G F)
    (few : F.card < cost r k) : ∀ v, 1 ≤ H.degree v := by
  intro v
  have hv : v ∈ endpoints F := by
    by_contra h
    obtain ⟨f,hf⟩ := crit.avoid hr (endpoints F) ⟨v,h⟩
    exact few.not_ge (lower_of_coloring crit del (f := f) hf)
  obtain ⟨e,he,mem⟩ := mem_biUnion.mp hv
  apply (H.degree_pos_iff_exists_adj v).mpr
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : H.Adj x y := by
      change s(x,y) ∈ H.edgeSet
      rwa [eq]
    simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨_,hxy⟩
    exact ⟨_,hxy.symm⟩

theorem account [DecidableRel H.Adj] (eq : H.edgeSet = (F : Set (Sym2 V)))
    (hr : 0 < r) (hk : k ≤ r) (crit : Critical G r)
    (del : Deletion (k+1) G F) (few : F.card < cost r k) :
    (r+1)^2 + (k+1)*Fintype.card V ≤ 2*(k+1)*(r+1) + 2*(k+1)*F.card := by
  have le : H.edgeFinset.card ≤ F.card := by
    apply card_le_card
    intro e he
    have hm := mem_edgeFinset.mp he
    rwa [eq] at hm
  obtain ⟨c⟩ := del.2
  have within (x y : V) (h : G.Adj x y) (same : c x = c y) : H.Adj x y := by
    change s(x,y) ∈ H.edgeSet
    rw [eq]
    by_contra miss
    exact c.valid (deleteEdges_adj.mpr ⟨h,miss⟩) same
  have no := covered eq hr crit del few
  have a := sum_bound (H := H) crit (fun x ↦ c x) within no (by omega)
  exact a.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

theorem obstruction (hr : 0 < r) (hk : k ≤ r) (crit : Critical G r)
    (del : Deletion (k+1) G F) (few : F.card < cost r k) :
    (r+1)^2 + (k+1)*Fintype.card V ≤ 2*(k+1)*(r+1) + 2*(k+1)*F.card := by
  apply account (H := fromEdgeSet (F : Set (Sym2 V))) _ hr hk crit del few
  rw [edgeSet_fromEdgeSet]
  exact Set.Subset.antisymm Set.sdiff_subset fun _ he ↦
    ⟨he, G.not_isDiag_of_mem_edgeSet (del.1 he)⟩

theorem bipartite (hr : 0 < r) (hn : r^2 ≤ 2*Fintype.card V)
    (crit : Critical G r) (del : Deletion 2 G F) : r.choose 2 ≤ F.card := by
  by_contra! few
  have bound := obstruction (k := 1) hr hr crit del (by rwa [cost_one])
  have half : 2 * r.choose 2 ≤ r*(r-1) := by rw [Nat.choose_two_right]; omega
  have product : r*(r-1) + r = r^2 := by
    rw [← Nat.mul_succ, show (r-1).succ = r by omega,pow_two]
  nlinarith only [bound,half,product,hn,show F.card + 1 ≤ r.choose 2 from few]

end Bipartization.Degree
