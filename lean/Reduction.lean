import Radices
import Sizing
import Universal

/-! Uniform reduction to two finite families of Fourier matrices. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {p n m : ℕ} [NeZero p] {K J : Type} [CommRing K] [Fintype J] {d : ℤ}

/-- A bound on the number of binary gates per input for lengths up to n. -/
def Budget (R : Radix p K) (n m : ℕ) : Prop :=
  ∀ j : ℕ, p^j ≤ n →
    ∃ (A : Type) (_ : Fintype A) (C : Circuit (Grid p j) A (Grid p j) K),
      Fintype.card A ≤ p^j*m ∧ R.realizes C

lemma grid_size (p j : ℕ) : Fintype.card (Grid p j) = p^j := by
  simp [Grid]

theorem make_layer {R : Radix p K} (D : Coordinates K J d)
    (small : Fintype.card J ≤ 2) (hp : 1 < p) (hs : p ≤ 3)
    (hn : 4*m+6 ≤ n) (cost : Budget R n m) : Layer d n (6*m+9) := by
  obtain ⟨j,k,hj,hk,hw,lo,hi⟩ := fit hp hs hn
  obtain ⟨A,_,C,size,works⟩ := cost j hj
  apply (R.transform C works).layer D small _ hw
  · rwa [grid_size]
  · rwa [grid_size]
  · rw [grid_size]
    have h := Nat.mul_le_mul_left (p^j) hk
    nlinarith only [h,size]

/-- All pairs on exactly n vertices, for one shared undirected capacity on each edge.
The schedules can be chosen independently of the alphabet. -/
theorem reduction (hn : 4*m+6 ≤ n) (b : Budget two n m) (t : Budget three n m) :
    Universal n (6*m+9) :=
  two_three (make_layer binaryCoordinates (by simp) (by decide) (by decide) hn b)
    (make_layer ternaryCoordinates (by simp) (by decide) (by decide) hn t)

end ShiftNet

#print axioms ShiftNet.Budget
#print axioms ShiftNet.grid_size
#print axioms ShiftNet.make_layer
#print axioms ShiftNet.reduction
