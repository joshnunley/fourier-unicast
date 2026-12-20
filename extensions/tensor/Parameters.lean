import Orders

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open Real


theorem log_degree {d : ℝ} (hd : 1 ≤ d) :
    1/2 ≤ log (2*d) ∧ logb 2 (d+1) ≤ 2*log (2*d) := by
  have h2 : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hv := h2.trans (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2*d))
  refine ⟨hv,?_⟩
  rw [logb,div_le_iff₀ (by linarith : 0 < log (2:ℝ))]
  have hh := log_le_log (by linarith : 0 < d+1) (by linarith : d+1 ≤ 2*d)
  nlinarith

theorem depth {d y a : ℝ} (hd : 1 ≤ d) (hy : 2^112 * log (2*d) ≤ y)
    (ha : y/2 ≤ a) : 1000 ≤ a ∧ ∃ p : ℕ,
      (2:ℝ)^102 ≤ p ∧ y ≤ 128*log (2*d)*p ∧ (d+1)^p+1 ≤ (2:ℝ)^(a/8) := by
  obtain ⟨h1,h2⟩ := log_degree hd
  have h : 0 < 64*log (2*d) := by linarith
  have hy' : 1000 ≤ y := by linarith
  let p := ⌊y/(64*log (2*d))⌋₊
  have e : (p:ℝ) ≤ y/(64*log (2*d)) := Nat.floor_le (div_nonneg (by linarith) h.le)
  have l := (lt_div_iff₀ h).mpr (show ((2:ℝ)^102+1)*(64*log (2*d)) < y by linarith)
  have u : y/(64*log (2*d)) < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (2:ℝ)^102 ≤ p := by linarith
  have t := (div_lt_iff₀ h).mp u
  have hg := mul_le_mul_of_nonneg_right (show 1 ≤ (p:ℝ) by linarith) h.le
  refine ⟨by linarith,p,hp,by linarith,?_⟩
  calc
    _ ≤ 2*(d+1)^p := by linarith [one_le_pow₀ (show 1 ≤ d+1 by linarith) (n:=p)]
    _ = (2:ℝ)^(1+logb 2 (d+1)*p) := by
      rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,rpow_mul_natCast (by norm_num),
        rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      linarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ p), (le_div_iff₀ h).mp e]

end ShiftNet.Width

#print axioms ShiftNet.Width.log_degree
#print axioms ShiftNet.Width.depth
