import Resolvent

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
variable {S I : Type} [Fintype S] [DecidableEq S]
variable {A : Matrix S S K} {m p : ℕ}


def leftFactor (A : Matrix S S K) (m : ℕ) (v : Fin p → K) :
    Matrix (S × Fin p) S K :=
  Matrix.of fun a t => v a.2 ^ p * resolvent A m (v a.2) a.1 t

def rightFactor (A : Matrix S S K) (E : Matrix S I K) (v : Fin p → K) :
    Matrix S (I × Fin p) K :=
  Matrix.of fun t b => ∑ j : Fin p, (A^(p-j.val) * E) t b.1 * (Matrix.vandermonde v)⁻¹ j b.2

/-- Far coordinates have a common factorization through a single copy of the states.
Right multiplication by the Vandermonde basis assigns the residual exponent p-j
to the j-th column.  Thus every row factor uses the same exponent p. -/
theorem interpolation (h : A^m = 0) (E : Matrix S I K) (v : Fin p → K)
    (hv : Function.Injective v) {s : S} {i : I}
    (hz : ∀ j < p, (A^j * E) s i = 0) (a b : Fin p) :
    (leftFactor A m v * rightFactor A E v) (s,a) (i,b) =
      (resolvent A m (v a) * E) s i * delta K a b := by
  let V := Matrix.vandermonde v
  have iv : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  have huv (j : Fin p) :
      v a ^ p * (resolvent A m (v a) * (A^(p-j.val) * E)) s i =
        (resolvent A m (v a) * E) s i * V a j := by
    rw [far_entry (p:=p-j.val) h E (v a) s i (fun k hk => hz k (by omega)),
      show V a j = v a ^ j.val from Matrix.vandermonde_apply _ _ _]
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel j.isLt.le]
  have de : delta K a b = (V * V⁻¹) a b := by simp [iv,Matrix.one_apply,delta]
  rw [de,Matrix.mul_apply]
  conv_rhs => arg 2; rw [Matrix.mul_apply]
  simp only [leftFactor,rightFactor,Matrix.of_apply,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,← huv,Matrix.mul_apply]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro t _
  ring

end ShiftNet.Width

#print axioms ShiftNet.Width.interpolation
