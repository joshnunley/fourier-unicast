import Growth

/-! The size and routing estimates, including all roundings. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open Real Filter
variable {a : ℝ}

theorem rates (ha : 0 ≤ a) (b : Fast two a) (t : Fast three a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      42 ≤ n ∧ ∃ w : ℕ, w ≤ D * (log n)^a ∧ Universal n w ∧ Regular n w := by
  obtain ⟨B,hB,b₁⟩ := b.estimate ha (by decide)
  obtain ⟨T,hT,t₁⟩ := t.estimate ha (by decide)
  let L := max B T
  have hL : 0 < L := hB.trans_le (le_max_left ..)
  refine ⟨6*L+15,by positivity,?_⟩
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventual_room a hL,l.eventually_ge_atTop 1,
    eventually_ge_atTop 42] with n hn hl big
  change 1 ≤ log n at hl
  let m := ⌈L * (log n)^a⌉₊
  have pos := one_le_rpow hl ha
  have le : L * (log n)^a ≤ m := Nat.le_ceil _
  have up : (m:ℝ) < _ := Nat.ceil_lt_add_one (mul_nonneg hL.le (by linarith : 0 ≤ (log n)^a))
  have p := b₁ n hl m (le_trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (by linarith : 0 ≤ (log n)^a)) le)
  have q := t₁ n hl m (le_trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (by linarith : 0 ≤ (log n)^a)) le)
  refine ⟨big,6*m+9,?_,reduction hn p q,cubic_reduction hn p q⟩
  push_cast
  nlinarith only [up,pos]

lemma radius {n : ℕ} (big : 42 ≤ n) :
    ∃ r : ℕ, 2*21^r ≤ n ∧ log n ≤ 41*(r:ℝ) := by
  let r := Nat.log 21 (n/2)
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide : 1 < 21) (by
    rw [pow_one]; omega)
  have lo : 21^r ≤ n / 2 := Nat.pow_log_le_self 21 (by omega)
  have hi : n / 2 < 21^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨r,by omega,?_⟩
  have u : (n:ℝ) ≤ 2 * 21^(r+1) := by exact_mod_cast (show n ≤ 2 * 21^(r+1) by omega)
  have h := log_le_log (by exact_mod_cast (by omega : 0 < n)) u
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  push_cast at h
  have x := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have y := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 21)
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  nlinarith only [h,x,mul_le_mul_of_nonneg_left y (by linarith : (0:ℝ) ≤ r+1),hr']

end ShiftNet

#print axioms ShiftNet.rates
#print axioms ShiftNet.radius
