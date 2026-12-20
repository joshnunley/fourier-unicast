import Spread
import Mathlib.Analysis.SpecialFunctions.Pow.Real


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


open Real

/-- Quantitative form of the large-order hypothesis on the number h of
intermediate permutations, for a cap of C n^(-a). -/
theorem meets_threshold {n a C : ℝ} {h : ℕ} (hn : 2 ≤ n) (hc : 0 < C)
    (size : 4 * C * (2*C)^h < n ^ (a * ((h : ℝ)+1) - 3)) :
    let b := C * n^(-a)
    n*b*(n*b/(n-1))^h < (n⁻¹/2)^2 := by
  have np : 0 < n := by linarith
  let b := C * n^(-a)
  have bp : 0 < b := by unfold b; positivity
  have u : n*b/(n-1) ≤ 2*b := by
    rw [div_le_iff₀ (by linarith : 0 < n-1)]
    nlinarith
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (by positivity) (by linarith : 0 ≤ n-1)) u h) (mul_pos np bp).le
  refine lt_of_le_of_lt v ?_
  have e : n ^ (a * ((h : ℝ)+1) - 3) = (n^a)^h * n^a / n^3 := by
    rw [Real.rpow_sub np,mul_add,mul_one,Real.rpow_add np,Real.rpow_mul_natCast np.le]
    norm_cast
  rw [e,lt_div_iff₀ (by positivity)] at size
  unfold b
  rw [Real.rpow_neg np.le,← mul_assoc 2,mul_pow (2*C),inv_pow]
  have np' : 0 < n^a := by positivity
  field_simp
  rw [mul_comm C 2]
  linarith only [size]

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.meets_threshold
