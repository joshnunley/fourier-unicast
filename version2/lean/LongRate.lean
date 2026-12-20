import LongGrowth

noncomputable section
open Real Filter
namespace ShiftNet.Long

def period (L a : ℝ) (n : ℕ) := n + 2 * ⌈L * n * (log n)^a⌉₊

theorem clock_bound {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {n : ℕ}
    (hn : 1 ≤ (n:ℝ)) (hn' : 1 ≤ log (n:ℝ)) :
    (period L a n : ℝ) ≤ (3+2*L)*n*(log n)^a := by
  have t := one_le_rpow hn' ha
  have b : (n:ℝ) ≤ n*(log n)^a := le_mul_of_one_le_right (by positivity) t
  have rnd := Nat.ceil_lt_add_one (show 0 ≤ L*n*(log n)^a by positivity)
  unfold period
  push_cast
  linarith only [hn,b,rnd]

/-- Absorb the log-log loss into the spare exponent. The constant is uniform in
the fractional routing and the stretch, subject to the displayed size bound. -/
theorem absorb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a+b < 1) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    log (m:ℝ) ≤ (2 + log (log (n:ℝ))) * log n →
    (period L a n : ℝ) * (log m)^b ≤ ((3+2*L)*3^b) * n * log n := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tiny := (isLittleO_log_rpow_rpow_atTop b (sub_pos.mpr h)).comp_tendsto t
  filter_upwards [tiny.def (show (0:ℝ) < 1 by norm_num),t.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop 1,eventually_ge_atTop 1] with n l hn hll pos
  change 1 ≤ log (log (n:ℝ)) at hll
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast pos
  have u := clock_bound hL ha hp hn
  have p : 0 < log (n:ℝ) := by linarith
  have r : 0 < log (log (n:ℝ)) := by linarith
  change ‖log (log (n:ℝ)) ^ b‖ ≤ 1 * ‖(log (n:ℝ)) ^ (1-(a+b))‖ at l
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at l
  intro m w
  have v : log (m:ℝ) ≤ (3*log (log (n:ℝ)))*log n :=
    w.trans (mul_le_mul_of_nonneg_right (by linarith) p.le)
  have z := rpow_le_rpow (log_natCast_nonneg m) v hb.le
  rw [mul_rpow (by positivity) p.le,mul_rpow (by norm_num) r.le] at z
  refine (mul_le_mul u z (by positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (show 0 ≤ (3:ℝ)^b by positivity)) (show 0 ≤ (log (n:ℝ))^b by positivity))
    (show 0 ≤ (3+2*L)*n*(log n)^a by positivity)).trans ?_
  have eq : (log (n:ℝ))^a * (log n)^b * (log n)^(1-(a+b)) = log n := by
    rw [← rpow_add p,← rpow_add p,add_sub_cancel,rpow_one]
  calc
    _ = ((3+2*L)*3^b)*n * ((log (n:ℝ))^a * (log n)^b * (log n)^(1-(a+b))) := by ring
    _ ≤ _ := by rw [eq]

def factor (L b : ℝ) := (3+2*L)*3^b*2952

theorem separation {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a+b < 1)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, log n ≤ 2952*c →
    (period L a n : ℝ) * (log (order n (width n)))^b ≤ factor L b * n * c := by
  filter_upwards [absorb ha hb h hL,enough (show (0:ℝ)<1 by norm_num)] with n s t
  intro c hc
  apply (s _ t.2.2.2).trans
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ ((3+2*L)*3^b)*n by positivity)]

end ShiftNet.Long
#print axioms ShiftNet.Long.separation
