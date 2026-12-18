import Transform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Inversion over a ring by tensoring the one-digit orthogonality relation. No division is needed in the proof. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {p : ℕ} [NeZero p] {K A : Type} [CommRing K]

abbrev Grid (p k : ℕ) := Fin k → Fin p

structure Radix (p : ℕ) [NeZero p] (K : Type) [CommRing K] where
  χ : Fin p → Fin p → K
  norm : K
  add : ∀ a b c, χ a (b+c) = χ a b * χ a c
  dual : ∀ i j, norm * ∑ b, χ (-i) b * χ b j = if i = j then 1 else 0

namespace Radix
variable (R : Radix p K) {k : ℕ}

def kernel (a b : Grid p k) := ∏ i, R.χ (a i) (b i)

lemma character (a b c : Grid p k) :
    R.kernel a (b+c) = R.kernel a b * R.kernel a c := by
  simp only [kernel,Pi.add_apply,R.add,prod_mul_distrib]

lemma orthogonal (a b : Grid p k) :
    R.norm^k * (∑ t : Grid p k, R.kernel (-a) t * R.kernel t b) = if a = b then 1 else 0 := by
  let f (i : Fin k) (j : Fin p) := R.χ (-(a i)) j * R.χ j (b i)
  have h : (∑ t : Grid p k, R.kernel (-a) t * R.kernel t b) = ∏ i, ∑ j, f i j := by
    rw [Fintype.prod_sum (κ := fun _ => Fin p) f]
    exact sum_congr rfl fun t _ => by rw [kernel,kernel,← prod_mul_distrib]; rfl
  have hs : R.norm^k = ∏ _i : Fin k, R.norm := by simp
  rw [h,hs,← prod_mul_distrib]
  simp only [f,R.dual,prod_ite_zero,prod_const_one,mem_univ,forall_true_left,funext_iff]

def eval (x : Grid p k → K) (a : Grid p k) := ∑ b, R.kernel a b * x b

lemma inverse (x : Grid p k → K) (a : Grid p k) :
    R.norm^k * R.eval (R.eval x) (-a) = x a := by
  unfold eval
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  have eq (b : Grid p k) :
      (∑ t, R.norm ^ k * R.kernel (-a) t * R.kernel t b * x b) =
      (if a = b then x b else 0) := by
    rw [← sum_mul]
    have e := R.orthogonal a b
    simp only [mul_sum,← mul_assoc] at e
    rw [e]
    split <;> simp
  simp_rw [eq]
  simp

def realizes (C : Circuit (Grid p k) A (Grid p k) K) := C.run = R.eval

def reverse (C : Circuit (Grid p k) A (Grid p k) K) : Circuit (Grid p k) A (Grid p k) K :=
  { C with read := fun a => C.read (-a), scale := fun a => R.norm^k * C.scale (-a) }

def transform (C : Circuit (Grid p k) A (Grid p k) K) (h : R.realizes C) :
    Transform (Grid p k) (Grid p k) A A K where
  forward := C
  backward := R.reverse C
  χ := R.kernel
  add := R.character
  formula := by unfold realizes at h; rw [h]; exact fun _ _ => rfl
  invert x := by
    ext a
    change R.norm ^ k * C.scale (-a) * C.val (C.read (-a)) (C.run x) = x a
    rw [mul_assoc]
    change R.norm ^ k * C.run (C.run x) (-a) = _
    unfold realizes at h
    rw [h,R.inverse]

end Radix
end ShiftNet

#print axioms ShiftNet.Radix
#print axioms ShiftNet.Radix.kernel
#print axioms ShiftNet.Radix.character
#print axioms ShiftNet.Radix.orthogonal
#print axioms ShiftNet.Radix.eval
#print axioms ShiftNet.Radix.inverse
#print axioms ShiftNet.Radix.realizes
#print axioms ShiftNet.Radix.reverse
#print axioms ShiftNet.Radix.transform
