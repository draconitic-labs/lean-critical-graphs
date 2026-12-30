module

public import Critical.Small

/-!
# Finite certificates for the first few orders

A list of oriented edges specifies an undirected graph. A certificate
gives a coloring after removing each vertex, a contradiction from any
purported r-coloring and one coloring for each smaller target. The
last colorings need only bound the number of monochromatic edges.
-/

@[expose] public section
noncomputable section
namespace Bipartization

open SimpleGraph Finset
open scoped Classical

def Winner (r n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), Critical G r ∧
    ∀ k > 0, ∃ F, Deletion (k+1) G F ∧ F.card ≤ cost r k

namespace Certificate
variable {n r q : ℕ}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

def graph (E : Edges n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y ↦ (x,y) ∈ E

def conflicts (E : Edges n) (c : Fin n → Fin q) : Edges n :=
  E.filter fun p ↦ c p.1 == c p.2

def read (q : ℕ) [NeZero q] (vals : List ℕ) (x : Fin n) : Fin q :=
  ⟨vals[x.val]?.getD 0 % q, Nat.mod_lt _ (NeZero.pos q)⟩

def witness (r : ℕ) [NeZero r] (rows : List (List ℕ)) (v x : Fin n) : Fin r :=
  read r (rows[v.val]?.getD []) x

theorem punctures (E : Edges n) (w : Fin n → Fin n → Fin r)
    (valid : ∀ v, ∀ e ∈ E, e.1 ≠ v → e.2 ≠ v → w v e.1 ≠ w v e.2) :
    Punctures (graph E) r := by
  refine fun v ↦ ⟨w v,fun x y hx hy adj ↦ ?_⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp adj with ⟨_,h|h⟩
  · exact valid v (x,y) h hx hy
  exact (valid v (y,x) h hy hx).symm

theorem contradiction (E : Edges n)
    (no : ∀ f : Fin n → Fin r, (∀ x y, (x,y) ∈ E → x ≠ y → f x ≠ f y) → False) :
    ¬(graph E).Colorable r := by
  rintro ⟨c⟩
  exact no c (fun x y h ne ↦ c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,Or.inl h⟩))

theorem cut (E : Edges n) (G : SimpleGraph (Fin n)) (le : G ≤ graph E)
    (c : Fin n → Fin q) : ∃ F, Deletion q G F ∧ F.card ≤ (conflicts E c).length := by
  let L := (conflicts E c).map fun p ↦ s(p.1,p.2)
  let F := L.toFinset.filter (fun e ↦ e ∈ G.edgeSet)
  have includes (x y) (edge : (x,y) ∈ E) (eq : c x = c y) : s(x,y) ∈ L.toFinset := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨edge,beq_iff_eq.mpr eq⟩,rfl⟩
  refine ⟨F,⟨fun _ h ↦ (mem_filter.mp h).2,?_⟩,?_⟩
  · refine ⟨Coloring.mk c ?_⟩
    intro x y adj eq
    obtain ⟨h,hd⟩ := deleteEdges_adj.mp adj
    apply hd
    refine mem_filter.mpr ⟨?_,h⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp (le h) with ⟨_,a|a⟩
    · exact includes x y a eq
    rw [Sym2.eq_swap]
    exact includes y x a eq.symm
  · calc
      _ ≤ L.toFinset.card := card_filter_le _ _
      _ ≤ L.length := List.toFinset_card_le L
      _ = (conflicts E c).length := List.length_map _

theorem realize [NeZero n] (E : Edges n)
    (p : Punctures (graph E) r) (h : ¬ (graph E).Colorable r)
    (targets : ∀ k, 0 < k → k < r → ∃ f : Fin n → Fin (k+1),
      (conflicts E f).length ≤ cost r k) : Winner r n := by
  obtain ⟨G,le,hG⟩ := extract p h
  refine ⟨G,hG,fun k hk ↦ ?_⟩
  by_cases lt : k < r
  · obtain ⟨f,hf⟩ := targets k hk lt
    obtain ⟨F,del,bound⟩ := cut E G le f
    exact ⟨F,del,bound.trans hf⟩
  have good : G.Colorable (k+1) := Colorable.mono (by omega : r+1 ≤ k+1)
    (chromaticNumber_eq_iff_colorable_not_colorable.mp hG.1).1
  exact ⟨∅,⟨by simp,by simpa using good⟩,by simp⟩

end Certificate
end Bipartization
