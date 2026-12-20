import CutBound

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open ShiftNet.Mixing
variable {V I A B : Type} [AddCommGroup A] {k p : ℕ}
variable {G : Links V} {s t : I → V} {c : ℝ}


open Real

/-- No size cutoff depending on the degree. -/
theorem uniform_exchange [Fintype V] [Nonempty V]
    (plane : PlaneInput (AlgebraicClosure K)) {d : ℝ} (hd : 1 ≤ d)
    (g : Bound G d) (h4 : 4 ≤ Fintype.card V) (b : ℕ) (hb : 0 < b) (h : ExchangeCode K G b c) :
    1/(2^116 * log (2*d)) * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ c := by
  let n := (Fintype.card V:ℝ)
  have hn : 4 ≤ n := by unfold n; exact_mod_cast h4
  have hl : 0 < log (2*d) := by linarith [(log_degree hd).1]
  by_cases hs : startSize d ≤ n
  · apply le_trans _ (exchange_floor plane hd G g hs b hb _ h)
    have he : 1/((2:ℝ)^116 * log (2*d)) ≤ rate d := by
      unfold rate
      gcongr <;> norm_num
    gcongr
  apply le_trans _ (cut_exchange (by omega) b h)
  have he : n < exp ((2^112*log (2*d))^2) := lt_of_not_ge (fun z => hs (max_le hn z))
  have hz : √(log n) ≤ 2^112 * log (2*d) := by
    have ht := log_le_log (by linarith : 0 < n) he.le
    rw [log_exp] at ht
    exact (sqrt_le_sqrt ht).trans_eq (sqrt_sq (by positivity))
  apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1/(2^116*log (2*d)) * n^2 * b)).trans
  change _ ≤ n^2*b/9
  field_simp
  nlinarith [show 0 ≤ n^2*b by positivity]

end ShiftNet.Width

#print axioms ShiftNet.Width.uniform_exchange
