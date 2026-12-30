module

public import Critical.Certificate

/-!
# Six small instances

Edges are listed once, with the smaller endpoint first. The first
r vertices are a clique. Each witness row colors the graph with that
vertex removed. The final vectors bound the numbers of monochromatic
edges with 2 through r colors.
-/

@[expose] public section
noncomputable section
namespace Bipartization.Certificate
open SimpleGraph

theorem three (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by omega

theorem four (a b c d : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (x : Fin 4) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by omega

def E6_4 : Edges 6 :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2),
   (1,3), (2,4), (3,5), (4,5)]

theorem order6_4 : Winner 3 6 := by
  refine realize E6_4 ?_ ?_ ?_
  · refine punctures _ (witness 3
      [[0, 0, 2, 2, 0, 1],
       [0, 0, 2, 1, 1, 2],
       [0, 1, 0, 2, 2, 1],
       [0, 1, 2, 0, 1, 2],
       [0, 1, 2, 2, 0, 1],
       [0, 1, 2, 2, 1, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h03 := h 0 3 (by decide) (by decide)
    have h04 := h 0 4 (by decide) (by decide)
    have h05 := h 0 5 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h24 := h 2 4 (by decide) (by decide)
    have h35 := h 3 5 (by decide) (by decide)
    have h45 := h 4 5 (by decide) (by decide)
    have cover := three (f 0) (f 1) (f 2) h01 h02 h12
    have p3 := cover (f 3)
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 := by omega
    rcases split with rfl | rfl
    · refine ⟨read 2 [1, 0, 0, 1, 1, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [0, 1, 2, 0, 1, 2],?_⟩
      rw [cost,turanNumber_two]
      decide

def E7_4 : Edges 7 :=
  [(0,1), (0,2), (0,4), (0,5), (1,2), (1,3),
   (1,5), (2,3), (2,4), (3,6), (4,6), (5,6)]

theorem order7_4 : Winner 3 7 := by
  refine realize E7_4 ?_ ?_ ?_
  · refine punctures _ (witness 3
      [[0, 1, 2, 0, 0, 0, 1],
       [0, 0, 2, 1, 1, 1, 0],
       [0, 1, 0, 2, 2, 2, 0],
       [0, 1, 2, 0, 1, 2, 0],
       [0, 1, 2, 0, 0, 2, 1],
       [0, 1, 2, 0, 1, 0, 2],
       [0, 1, 2, 0, 1, 2, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h04 := h 0 4 (by decide) (by decide)
    have h05 := h 0 5 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h15 := h 1 5 (by decide) (by decide)
    have h23 := h 2 3 (by decide) (by decide)
    have h24 := h 2 4 (by decide) (by decide)
    have h36 := h 3 6 (by decide) (by decide)
    have h46 := h 4 6 (by decide) (by decide)
    have h56 := h 5 6 (by decide) (by decide)
    have cover := three (f 0) (f 1) (f 2) h01 h02 h12
    have p3 := cover (f 3)
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    have p6 := cover (f 6)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 := by omega
    rcases split with rfl | rfl
    · refine ⟨read 2 [0, 0, 0, 1, 1, 1, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [0, 1, 2, 0, 0, 2, 1],?_⟩
      rw [cost,turanNumber_two]
      decide

def E8_4 : Edges 8 :=
  [(0,1), (0,2), (0,3), (0,5), (0,6), (1,2),
   (1,4), (2,3), (3,5), (3,6), (3,7), (4,5),
   (4,7), (6,7)]

theorem order8_4 : Winner 3 8 := by
  refine realize E8_4 ?_ ?_ ?_
  · refine punctures _ (witness 3
      [[0, 1, 2, 0, 0, 1, 2, 1],
       [0, 0, 2, 1, 1, 2, 2, 0],
       [0, 1, 0, 2, 2, 1, 1, 0],
       [0, 1, 2, 0, 2, 1, 1, 0],
       [0, 1, 2, 1, 0, 2, 2, 0],
       [0, 1, 2, 1, 2, 0, 2, 0],
       [0, 1, 2, 1, 0, 2, 0, 2],
       [0, 1, 2, 1, 0, 2, 2, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h03 := h 0 3 (by decide) (by decide)
    have h05 := h 0 5 (by decide) (by decide)
    have h06 := h 0 6 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h14 := h 1 4 (by decide) (by decide)
    have h23 := h 2 3 (by decide) (by decide)
    have h35 := h 3 5 (by decide) (by decide)
    have h36 := h 3 6 (by decide) (by decide)
    have h37 := h 3 7 (by decide) (by decide)
    have h45 := h 4 5 (by decide) (by decide)
    have h47 := h 4 7 (by decide) (by decide)
    have h67 := h 6 7 (by decide) (by decide)
    have cover := three (f 0) (f 1) (f 2) h01 h02 h12
    have p3 := cover (f 3)
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    have p6 := cover (f 6)
    have p7 := cover (f 7)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 := by omega
    rcases split with rfl | rfl
    · refine ⟨read 2 [1, 0, 0, 1, 1, 0, 0, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [0, 1, 2, 0, 0, 1, 1, 2],?_⟩
      rw [cost,turanNumber_two]
      decide

def E8_5 : Edges 8 :=
  [(0,1), (0,2), (0,3), (0,7), (1,2), (1,3),
   (1,4), (1,5), (2,3), (2,4), (2,6), (3,4),
   (3,5), (3,6), (3,7), (4,5), (4,6), (5,7),
   (6,7)]

theorem order8_5 : Winner 4 8 := by
  refine realize E8_5 ?_ ?_ ?_
  · refine punctures _ (witness 4
      [[0, 1, 2, 3, 0, 2, 1, 0],
       [0, 0, 2, 3, 1, 0, 0, 1],
       [0, 1, 0, 3, 0, 2, 2, 1],
       [0, 1, 2, 0, 3, 0, 0, 1],
       [0, 1, 2, 3, 0, 2, 0, 1],
       [0, 1, 2, 3, 0, 0, 1, 2],
       [0, 1, 2, 3, 0, 2, 0, 1],
       [0, 1, 2, 3, 0, 2, 1, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h03 := h 0 3 (by decide) (by decide)
    have h07 := h 0 7 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h14 := h 1 4 (by decide) (by decide)
    have h15 := h 1 5 (by decide) (by decide)
    have h23 := h 2 3 (by decide) (by decide)
    have h24 := h 2 4 (by decide) (by decide)
    have h26 := h 2 6 (by decide) (by decide)
    have h34 := h 3 4 (by decide) (by decide)
    have h35 := h 3 5 (by decide) (by decide)
    have h36 := h 3 6 (by decide) (by decide)
    have h37 := h 3 7 (by decide) (by decide)
    have h45 := h 4 5 (by decide) (by decide)
    have h46 := h 4 6 (by decide) (by decide)
    have h57 := h 5 7 (by decide) (by decide)
    have h67 := h 6 7 (by decide) (by decide)
    have cover := four (f 0) (f 1) (f 2) (f 3) h01 h02 h03 h12 h13 h23
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    have p6 := cover (f 6)
    have p7 := cover (f 7)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases split with rfl | rfl | rfl
    · refine ⟨read 2 [1, 0, 0, 0, 1, 1, 1, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [1, 2, 0, 0, 2, 1, 1, 2],?_⟩
      rw [cost,turanNumber_two]
      decide
    · refine ⟨read 4 [0, 1, 2, 3, 0, 0, 1, 2],?_⟩
      rw [cost,turanNumber_three]
      decide

def E9_5 : Edges 9 :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,7),
   (1,2), (1,3), (1,4), (1,6), (1,7), (2,3),
   (2,5), (2,6), (2,7), (3,4), (3,5), (3,6),
   (4,8), (5,8), (6,8), (7,8)]

theorem order9_5 : Winner 4 9 := by
  refine realize E9_5 ?_ ?_ ?_
  · refine punctures _ (witness 4
      [[0, 1, 2, 3, 0, 0, 0, 0, 1],
       [0, 0, 2, 3, 1, 1, 1, 1, 0],
       [0, 1, 0, 3, 2, 2, 2, 2, 0],
       [0, 1, 2, 0, 3, 3, 3, 3, 0],
       [0, 1, 2, 3, 0, 1, 0, 3, 2],
       [0, 1, 2, 3, 2, 0, 0, 3, 1],
       [0, 1, 2, 3, 2, 1, 0, 3, 0],
       [0, 1, 2, 3, 2, 1, 0, 0, 3],
       [0, 1, 2, 3, 2, 1, 0, 3, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h03 := h 0 3 (by decide) (by decide)
    have h04 := h 0 4 (by decide) (by decide)
    have h05 := h 0 5 (by decide) (by decide)
    have h07 := h 0 7 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h14 := h 1 4 (by decide) (by decide)
    have h16 := h 1 6 (by decide) (by decide)
    have h17 := h 1 7 (by decide) (by decide)
    have h23 := h 2 3 (by decide) (by decide)
    have h25 := h 2 5 (by decide) (by decide)
    have h26 := h 2 6 (by decide) (by decide)
    have h27 := h 2 7 (by decide) (by decide)
    have h34 := h 3 4 (by decide) (by decide)
    have h35 := h 3 5 (by decide) (by decide)
    have h36 := h 3 6 (by decide) (by decide)
    have h48 := h 4 8 (by decide) (by decide)
    have h58 := h 5 8 (by decide) (by decide)
    have h68 := h 6 8 (by decide) (by decide)
    have h78 := h 7 8 (by decide) (by decide)
    have cover := four (f 0) (f 1) (f 2) (f 3) h01 h02 h03 h12 h13 h23
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    have p6 := cover (f 6)
    have p7 := cover (f 7)
    have p8 := cover (f 8)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases split with rfl | rfl | rfl
    · refine ⟨read 2 [0, 0, 0, 0, 1, 1, 1, 1, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [0, 1, 0, 1, 2, 2, 2, 2, 1],?_⟩
      rw [cost,turanNumber_two]
      decide
    · refine ⟨read 4 [0, 1, 2, 3, 0, 1, 0, 3, 2],?_⟩
      rw [cost,turanNumber_three]
      decide

def E10_5 : Edges 10 :=
  [(0,1), (0,2), (0,3), (0,4), (0,6), (0,7),
   (0,9), (1,2), (1,3), (1,5), (1,6), (2,3),
   (2,4), (2,6), (3,4), (3,5), (4,7), (4,8),
   (4,9), (5,7), (5,8), (6,7), (6,8), (6,9),
   (8,9)]

theorem order10_5 : Winner 4 10 := by
  refine realize E10_5 ?_ ?_ ?_
  · refine punctures _ (witness 4
      [[0, 1, 2, 3, 1, 0, 0, 2, 3, 2],
       [0, 0, 2, 3, 1, 1, 1, 2, 3, 2],
       [0, 1, 0, 3, 2, 2, 2, 1, 0, 1],
       [0, 1, 2, 0, 3, 2, 3, 1, 0, 1],
       [0, 1, 2, 3, 0, 2, 3, 1, 0, 1],
       [0, 1, 2, 3, 1, 0, 3, 2, 0, 2],
       [0, 1, 2, 3, 1, 0, 0, 2, 3, 2],
       [0, 1, 2, 3, 1, 2, 3, 0, 0, 2],
       [0, 1, 2, 3, 1, 0, 3, 2, 0, 2],
       [0, 1, 2, 3, 1, 0, 3, 2, 2, 0]]) ?_
    decide
  · apply contradiction
    intro f h
    have h01 := h 0 1 (by decide) (by decide)
    have h02 := h 0 2 (by decide) (by decide)
    have h03 := h 0 3 (by decide) (by decide)
    have h04 := h 0 4 (by decide) (by decide)
    have h06 := h 0 6 (by decide) (by decide)
    have h07 := h 0 7 (by decide) (by decide)
    have h09 := h 0 9 (by decide) (by decide)
    have h12 := h 1 2 (by decide) (by decide)
    have h13 := h 1 3 (by decide) (by decide)
    have h15 := h 1 5 (by decide) (by decide)
    have h16 := h 1 6 (by decide) (by decide)
    have h23 := h 2 3 (by decide) (by decide)
    have h24 := h 2 4 (by decide) (by decide)
    have h26 := h 2 6 (by decide) (by decide)
    have h34 := h 3 4 (by decide) (by decide)
    have h35 := h 3 5 (by decide) (by decide)
    have h47 := h 4 7 (by decide) (by decide)
    have h48 := h 4 8 (by decide) (by decide)
    have h49 := h 4 9 (by decide) (by decide)
    have h57 := h 5 7 (by decide) (by decide)
    have h58 := h 5 8 (by decide) (by decide)
    have h67 := h 6 7 (by decide) (by decide)
    have h68 := h 6 8 (by decide) (by decide)
    have h69 := h 6 9 (by decide) (by decide)
    have h89 := h 8 9 (by decide) (by decide)
    have cover := four (f 0) (f 1) (f 2) (f 3) h01 h02 h03 h12 h13 h23
    have p4 := cover (f 4)
    have p5 := cover (f 5)
    have p6 := cover (f 6)
    have p7 := cover (f 7)
    have p8 := cover (f 8)
    have p9 := cover (f 9)
    grind only
  · intro k hk lt
    have split : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases split with rfl | rfl | rfl
    · refine ⟨read 2 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0],?_⟩
      rw [cost_one]
      decide
    · refine ⟨read 3 [0, 2, 0, 2, 1, 1, 1, 2, 0, 2],?_⟩
      rw [cost,turanNumber_two]
      decide
    · refine ⟨read 4 [0, 1, 2, 3, 0, 0, 3, 1, 1, 2],?_⟩
      rw [cost,turanNumber_three]
      decide

end Bipartization.Certificate
