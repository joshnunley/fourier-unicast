import Parameters

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open Real


theorem scale_cost {N r y p b d w : ℝ}
    (hn : 0 ≤ N) (hr : N ≤ 2*r) (hb : 0 ≤ b) (hd : 0 < d)
    (hp : (2:ℝ)^102 ≤ p) (hy : y ≤ 128*d*p)
    (hw : r*(r*b*p)/2^100 < 2*w + 2*r^2*b) :
    1/(2^111 * d) * N^2 * b * y ≤ w := by
  have h1 : r^2*b*p/2^102 ≤ w := by
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ r^2*b by positivity)]
  calc
    _ ≤ 1/(2^111 * d) * N^2 * b * (128*d*p) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = N^2*b*p/2^104 := by field_simp; ring
    _ ≤ r^2*b*p/2^102 := by
      have hpp : 0 ≤ p := by linarith
      linarith [mul_le_mul_of_nonneg_right (show N^2 ≤ 4*r^2 by nlinarith)
        (show 0 ≤ b*p by positivity)]
    _ ≤ w := h1

def startSize (d : ℝ) := max 4 (exp ((2^112*log (2*d))^2))
def rate (d : ℝ) := 1/(2^111*log (2*d))

theorem rate_pos {d : ℝ} (hd : 1 ≤ d) : 0 < rate d := by
  have h : 0 < log (2*d) := by linarith [(log_degree hd).1]
  unfold rate
  positivity

theorem large_size {d N : ℝ} (h : startSize d ≤ N) :
    4 ≤ N ∧ 2^112*log (2*d) ≤ √(log N) := by
  obtain ⟨h,k⟩ := max_le_iff.mp h
  have z := log_le_log (exp_pos _) k
  rw [log_exp] at z
  exact ⟨h,le_sqrt_of_sq_le z⟩

end ShiftNet.Width

#print axioms ShiftNet.Width.scale_cost
#print axioms ShiftNet.Width.rate_pos
#print axioms ShiftNet.Width.large_size
