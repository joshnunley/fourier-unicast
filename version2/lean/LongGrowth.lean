import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
open Real Filter
namespace ShiftNet.Long

/-- There are k+1 internal vertices per old edge, and k+2 hops. -/
def order (n k : ℕ) := 2*n + (3*n/2)*(k+1)
def stretch (n : ℕ) := (n:ℝ) ^ log (log (n:ℝ))
def width (n : ℕ) := 2 * (⌈stretch n / 2⌉₊ - 1)

theorem size (n k : ℕ) :
    n ≤ order n k ∧ (order n k : ℝ) ≤ 4*(n:ℝ)*(k+2) := by
  unfold order
  constructor
  · omega
  push_cast
  have h : ((3*n/2:ℕ):ℝ) ≤ 3*n := by exact_mod_cast (Nat.div_le_self (3*n) 2)
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem width_bounds {n : ℕ} (hn : (12:ℝ) ≤ n) (hll : 1 ≤ log (log (n:ℝ))) :
    0 < width n ∧ 2 ∣ width n ∧ stretch n ≤ (width n : ℝ)+2 ∧
    (width n : ℝ)+2 ≤ stretch n + 2 := by
  have t : (n:ℝ) ≤ stretch n := by
    unfold stretch
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by linarith) hll
  have lb := Nat.le_ceil (stretch n / 2)
  have ub := Nat.ceil_lt_add_one (show 0 ≤ stretch n/2 by linarith)
  have aux : 2 ≤ ⌈stretch n/2⌉₊ := by
    exact_mod_cast (show (2:ℝ) ≤ ⌈stretch n/2⌉₊ by linarith)
  unfold width
  refine ⟨by omega,dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ ⌈stretch n/2⌉₊ by omega),Nat.cast_ofNat,Nat.cast_one]
  constructor <;> linarith

theorem log_size {n k : ℕ} (hn : (12:ℝ) ≤ n) (hll : 1 ≤ log (log (n:ℝ)))
    (hi : (k:ℝ)+2 ≤ stretch n + 2) :
    log (order n k : ℝ) ≤ (2 + log (log (n:ℝ))) * log n := by
  have pos : 0 < (n:ℝ) := by linarith
  have s : (n:ℝ) ≤ stretch n := by
    unfold stretch
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by linarith) hll
  have t : 4*((k:ℝ)+2) ≤ n * stretch n := by nlinarith
  have h : (order n k:ℝ) ≤ (n:ℝ)^2 * stretch n := (size n k).2.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left t pos.le])
  have u := log_le_log (lt_of_lt_of_le pos (Nat.cast_le.mpr (size n k).1)) h
  rw [log_mul (by positivity) (by linarith),log_pow,stretch,log_rpow pos] at u
  push_cast at u
  linarith

theorem near_linear {n k : ℕ} {δ : ℝ} (hd : 0 < δ) (hn : (12:ℝ) ≤ n)
    (hl : 1 ≤ log (log (n:ℝ))) (big : 2 / δ ≤ log (log (n:ℝ)))
    (lo : stretch n ≤ (k:ℝ)+2) (hi : (k:ℝ)+2 ≤ stretch n + 2) :
    (order n k:ℝ) ^ (1-δ) ≤ (k:ℝ)+2 := by
  have pos : 0 < (n:ℝ) := by linarith
  have mp := lt_of_lt_of_le pos (Nat.cast_le.mpr (size n k).1)
  have ln := log_pos (show 1 < (n:ℝ) by linarith)
  have lm := log_pos (lt_of_lt_of_le (show 1 < (n:ℝ) by linarith)
    (Nat.cast_le.mpr (size n k).1))
  refine le_trans ?_ lo
  rw [stretch,← log_le_log_iff (rpow_pos_of_pos mp _) (rpow_pos_of_pos pos _),
    log_rpow mp,log_rpow pos]
  have h := log_size hn hl hi
  by_cases d : 1 ≤ δ
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-δ ≤ 0) lm.le).trans
      (mul_nonneg (by linarith) ln.le)
  have u := (div_le_iff₀ hd).mp big
  exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-δ)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ln.le)

theorem enough {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    0 < width n ∧ 2 ∣ width n ∧
    (order n (width n):ℝ) ^ (1-δ) ≤ (width n:ℝ)+2 ∧
    log (order n (width n):ℝ) ≤ (2 + log (log (n:ℝ))) * log n := by
  have t : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_ge_atTop 1),
    t.eventually (eventually_ge_atTop (2/δ)),eventually_ge_atTop 12] with n h b hn
  have s : (12:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a,e,l,u⟩ := width_bounds s h
  exact ⟨a,e,near_linear hd s h b l u,log_size s h u⟩

end ShiftNet.Long
#print axioms ShiftNet.Long.enough
