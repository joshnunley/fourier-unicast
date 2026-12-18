import Links
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity

/-! A potential that counts layers crossed. Works even if the ambient graph is disconnected. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Network
variable {V C : Type} [Fintype C] (N : Network V C)

def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => (ball x n).biUnion fun y => insert y (N.neighbors y)

lemma grows {x y : V} {n : ℕ} (h : y ∈ N.ball x n) : y ∈ N.ball x (n+1) := by
  rw [ball]
  exact mem_biUnion.mpr ⟨y,h,mem_insert_self _ _⟩

lemma stay (x : V) (n : ℕ) : x ∈ N.ball x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => exact N.grows ih

lemma moves {x y z : V} {n : ℕ} (h : y ∈ N.ball x n) (ha : N.adjacent y z) :
    z ∈ N.ball x (n+1) := by
  rw [ball]
  exact mem_biUnion.mpr ⟨y,h,mem_insert_of_mem (N.mem_neighbors.mpr ha)⟩

lemma growth (x : V) (n : ℕ) :
    (N.ball x n).card ≤ (2 * Fintype.card C + 1)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ]
    refine card_biUnion_le.trans ?_
    have h (y : V) (_ : y ∈ N.ball x n) :
        (insert y (N.neighbors y)).card ≤ 2 * Fintype.card C + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (N.degree y) 1)
    exact (sum_le_sum h).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ih)

def away (x y : V) (n : ℕ) : ℝ := if y ∈ N.ball x n then 0 else 1
def height (x : V) (r : ℕ) (y : V) : ℝ := ∑ n ∈ range r, N.away x y n

lemma at_start (x : V) (r : ℕ) : N.height x r x = 0 := by
  simp [height,away,N.stay]

lemma step (x : V) (r : ℕ) {y z : V} (h : N.adjacent y z) :
    N.height x r z - N.height x r y ≤ 1 := by
  cases r with
  | zero => simp [height]
  | succ n =>
    have local_step (i : ℕ) : N.away x z (i+1) ≤ N.away x y i := by
      by_cases h' : y ∈ N.ball x i
      · simp [away,h',N.moves h' h]
      · unfold away
        rw [if_neg h']
        split <;> norm_num
    have h₁ : N.away x z 0 ≤ 1 := by unfold away; split <;> norm_num
    have h₂ : 0 ≤ N.away x y n := by unfold away; split <;> norm_num
    unfold height
    rw [sum_range_succ' (N.away x z),sum_range_succ]
    linarith only [h₁,h₂,sum_le_sum (s := range n) (fun i _ => local_step i)]

end Network
end ShiftNet

#print axioms ShiftNet.Network.ball
#print axioms ShiftNet.Network.grows
#print axioms ShiftNet.Network.stay
#print axioms ShiftNet.Network.moves
#print axioms ShiftNet.Network.growth
#print axioms ShiftNet.Network.away
#print axioms ShiftNet.Network.height
#print axioms ShiftNet.Network.at_start
#print axioms ShiftNet.Network.step
