module

public import Critical.Drop
public import Critical.Exceptions
public import Critical.Threshold
public import Critical.Seeds
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The eventual bipartization number of critical graphs

For every fixed r ≥ 3 and every sufficiently large n, the minimum
over (r+1)-critical graphs on exactly n vertices is r choose 2.
-/

@[expose] public section
noncomputable section
namespace Bipartization
open Filter

variable {r n k : ℕ}

theorem realize (hr : 3 ≤ r) (n : ℕ) (hn : 3*r+1 ≤ n) :
    ∃ V : Type, ∃ _ : Fintype V, Fintype.card V = n ∧ Nonempty (Panel r V) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases big : 4*r+1 ≤ n
    · obtain ⟨V,inst,eq,⟨P⟩⟩ := ih (n-r) (by omega) (by omega)
      let _ := inst
      refine ⟨Fin r ⊕ V,inferInstance,?_,⟨P.prepend hr⟩⟩
      rw [Fintype.card_sum,Fintype.card_fin,eq]
      omega
    · let s := n-(3*r+1)
      have hs : s ≤ r := by unfold s; omega
      refine ⟨Split.Core r s,inferInstance,?_,⟨Split.panel hr hs⟩⟩
      rw [Split.size]
      unfold s
      omega

theorem large (hr : 3 ≤ r) (hn : 2*r+3 ≤ n) : Winner r n := by
  by_cases h : 3*r+1 ≤ n
  · obtain ⟨V,inst,eq,⟨P⟩⟩ := realize hr n h
    let _ := inst
    exact P.attain eq (by omega)
  let s := n-(2*r+2)
  have hs : s < r := by unfold s; omega
  have pos : 0 < s := by unfold s; omega
  have size : Fintype.card (Terminals.Space r s) = n := by
    rw [Terminals.size]
    unfold s
    omega
  exact (Terminals.panel hr hs pos).attain size (by omega)

/-- The graph can be chosen before the target number of colors. -/
theorem common_upper (hr : 3 ≤ r) (hn : 2*r ≤ n) (hl : r^2 ≤ 2*n) : Winner r n := by
  by_cases largeN : 2*r+3 ≤ n
  · exact large hr largeN
  have small : r ≤ 4 := by
    by_contra! h
    nlinarith [show 2*n ≤ 4*r+4 by omega]
  rcases (show r = 3 ∨ r = 4 by omega) with rfl|rfl
  · rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl|rfl|rfl
    · exact Certificate.order6_4
    · exact Certificate.order7_4
    exact Certificate.order8_4
  rcases (show n = 8 ∨ n = 9 ∨ n = 10 by omega) with rfl|rfl|rfl
  · exact Certificate.order8_5
  · exact Certificate.order9_5
  exact Certificate.order10_5

theorem cheaper (hk : 2 ≤ k) (hl : r^2 ≤ 2*n) : 2*cost r k ≤ n+1 := by
  have cf : (SimpleGraph.turanGraph r 2).CliqueFree (k+1) :=
    (SimpleGraph.turanGraph_cliqueFree (by decide : 0 < 2)).mono (by omega)
  have le : SimpleGraph.turanNumber r 2 ≤ SimpleGraph.turanNumber r k := by
    simpa only [Fintype.card_fin] using cf.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_two] at le
  have h : r*(r-1) ≤ r^2 := by rw [pow_two]; exact Nat.mul_le_mul_left r (by omega)
  unfold cost
  rw [Nat.choose_two_right]
  omega

/-- Either lower bound gives an exact value in the presence of a common witness. -/
theorem optimal_of_winner (hr : 3 ≤ r) (hk : 0 < k) (win : Winner r n)
    (hl : 2*cost r k ≤ n+1 ∨ r^2 ≤ 2*n) :
    IsLeast (counts r n (k+1)) (cost r k) := by
  have lb : ∀ d ∈ counts r n (k+1), cost r k ≤ d := by
    rintro _ ⟨G,F,hG,hF,rfl⟩
    rcases hl with hl|hl
    · exact lower (by omega) (by rwa [Fintype.card_fin]) hG hF
    by_cases one : k = 1
    · subst k
      rw [cost_one]
      exact Degree.bipartite (by omega) (by rwa [Fintype.card_fin]) hG hF
    exact lower (by omega) (by rw [Fintype.card_fin]; exact cheaper (by omega) hl) hG hF
  obtain ⟨G,hG,h⟩ := win
  obtain ⟨F,hF,le⟩ := h k hk
  exact ⟨⟨G,F,hG,hF,le_antisymm le (lb F.card ⟨G,F,hG,hF,rfl⟩)⟩,fun _ hd ↦ lb _ hd⟩

/-- The exact answer for a single target, at its own threshold. -/
theorem optimal (hr : 3 ≤ r) (hk : 0 < k) (hn : 2*r+3 ≤ n)
    (hl : 2*cost r k ≤ n+1) : IsLeast (counts r n (k+1)) (cost r k) :=
  optimal_of_winner hr hk (large hr hn) (.inl hl)

/-- A single graph attaining every minimum at once. -/
theorem simultaneous (hr : 3 ≤ r) (hn : 2*r ≤ n) (hl : r^2 ≤ 2*n) :
    ∃ G : SimpleGraph (Fin n), Critical G r ∧ ∀ k > 0,
      IsLeast (counts r n (k+1)) (cost r k) ∧ ∃ F, Deletion (k+1) G F ∧ F.card = cost r k := by
  obtain ⟨G,hG,h⟩ := common_upper hr hn hl
  refine ⟨G,hG,fun k hk ↦ ?_⟩
  have opt := optimal_of_winner hr hk (common_upper hr hn hl) (.inr hl)
  obtain ⟨F,hF,le⟩ := h k hk
  exact ⟨opt,F,hF,le_antisymm le (opt.2 ⟨G,F,hG,hF,rfl⟩)⟩

theorem minimum (hr : 3 ≤ r) (hn : 2*r ≤ n) (hl : r^2 ≤ 2*n) :
    IsLeast (counts r n 2) (r.choose 2) := by
  simpa only [cost_one] using
    optimal_of_winner (k := 1) hr (by decide) (common_upper hr hn hl) (.inr hl)

/-- Empty families have value infinity. -/
def value (r n : ℕ) : ℕ∞ := sInf ((fun d : ℕ ↦ (d : ℕ∞)) '' counts r n 2)

theorem value_eq (hr : 3 ≤ r) (hn : 2*r ≤ n) (hl : r^2 ≤ 2*n) :
    value r n = ↑(r.choose 2) := by
  have h := minimum hr hn hl
  apply le_antisymm
  · exact sInf_le ⟨_,h.1,rfl⟩
  apply le_sInf
  rintro _ ⟨d,hd,rfl⟩
  exact Nat.cast_le.mpr (h.2 hd)

theorem eventual (hr : 3 ≤ r) : ∀ᶠ n in atTop, value r n = ↑(r.choose 2) := by
  filter_upwards [eventually_ge_atTop (2*r),eventually_ge_atTop (r^2)] with n h g
  exact value_eq hr h (by omega)

/-- In the indexing by the actual chromatic number. -/
theorem erdos744_eventual (k : ℕ) (hk : 4 ≤ k) :
    ∀ᶠ n in atTop, value (k-1) n = ↑((k-1).choose 2) :=
  eventual (by omega)

/-- Even a diverging lower bound for *all larger orders* is impossible. -/
theorem no_growing_bound (hr : 3 ≤ r) :
    ¬ ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ᶠ N in atTop, ∀ n > N, ∀ d ∈ counts r n 2, f N ≤ d := by
  rintro ⟨f,tend,good⟩
  obtain ⟨N,hN,hf⟩ := (good.and (tend.eventually_ge_atTop (r.choose 2+1))).exists
  let n := N+3*r+1
  obtain ⟨G,hG,h⟩ := large (n := n) hr (by unfold n; omega)
  obtain ⟨F,hF,hle⟩ := h 1 (by decide)
  rw [cost_one] at hle
  have := hN n (by unfold n; omega) F.card ⟨G,F,hG,hF,rfl⟩
  omega

theorem erdos744 :
    ¬ ∃ k₀ : ℕ, ∀ k > k₀, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ᶠ N in atTop, ∀ n > N, ∀ d ∈ counts (k-1) n 2, f N ≤ d := by
  rintro ⟨k₀,h⟩
  exact no_growing_bound (r := k₀+4-1) (by omega) (h (k₀+4) (by omega))

end Bipartization
