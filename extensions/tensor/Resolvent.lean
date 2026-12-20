import Detection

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


/-- A finite evaluation because there are only finitely many causal levels. -/
def resolvent (A : Matrix S S K) (m : ℕ) (t : K) :=
  ∑ j ∈ range m, t^j • A^j

theorem expand_resolvent (h : A^m = 0) (t : K) :
    resolvent A m t = 1 + t • (resolvent A m t * A) := by
  have e : resolvent A m t = resolvent A (m+1) t := by
    simp [resolvent,sum_range_succ,h]
  conv_lhs => rw [e]
  simp only [resolvent,sum_range_succ',Matrix.sum_mul,Matrix.smul_mul,smul_sum,pow_zero,
    one_smul,pow_succ,smul_smul,add_comm]
  simp [mul_comm t]

theorem exact_transfer (h : A^m = 0) (E Z : Matrix S I K)
    (hz : Z = E + A * Z) : resolvent A m 1 * E = Z := by
  have a := expand_resolvent h 1
  rw [one_smul] at a
  have b := congrArg (resolvent A m 1 * ·) (show E = Z - A * Z from (sub_eq_iff_eq_add.mpr hz).symm)
  rw [Matrix.mul_sub,← Matrix.mul_assoc] at b
  have c := congrArg (· * Z) a
  rw [Matrix.add_mul,Matrix.one_mul] at c
  exact b.trans (sub_eq_iff_eq_add.mpr c)

theorem far_entry (h : A^m = 0) (E : Matrix S I K) (t : K) (s : S) (i : I)
    (hz : ∀ j < p, (A^j * E) s i = 0) :
    (resolvent A m t * E) s i = t^p * (resolvent A m t * (A^p * E)) s i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ih (fun j hj => hz j (by omega))]
    have a := congrArg (· * (A^p * E)) (expand_resolvent h t)
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc A,← pow_succ'] at a
    rw [a,Matrix.add_apply,hz p (by omega),zero_add,Matrix.smul_apply,smul_eq_mul,
      ← mul_assoc,← pow_succ]

end ShiftNet.Width

#print axioms ShiftNet.Width.expand_resolvent
#print axioms ShiftNet.Width.exact_transfer
#print axioms ShiftNet.Width.far_entry
