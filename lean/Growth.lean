import Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! The asymptotic hypothesis is explicit. The reduction itself uses the finite bound Budget. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open Real Filter
variable {p n m : ℕ} [NeZero p] {K : Type} [CommRing K] {R : Radix p K}
  {a L : ℝ}

def Fast (R : Radix p K) (a : ℝ) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ j : ℕ,
    ∃ (A : Type) (_ : Fintype A) (C : Circuit (Grid p j) A (Grid p j) K),
      (Fintype.card A : ℝ) ≤ ((p^j : ℕ):ℝ) * (L * (1+(j:ℝ))^a) ∧ R.realizes C

omit [NeZero p] in
lemma digits_le (hp : 2 ≤ p) (hn : 1 ≤ log n) {j : ℕ} (hj : p^j ≤ n) :
    1 + (j:ℝ) ≤ 3 * log n := by
  have two : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h := Nat.pow_le_pow_left hp j
  have le : (2:ℝ)^j ≤ n := by exact_mod_cast h.trans hj
  have aux := log_le_log (by positivity) le
  rw [log_pow] at aux
  nlinarith only [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg j),aux,hn]

theorem Fast.estimate (fast : Fast R a) (ha : 0 ≤ a) (hp : 2 ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ log n →
      ∀ m : ℕ, B * (log n)^a ≤ m → Budget R n m := by
  obtain ⟨b,hb,h⟩ := fast
  refine ⟨b * 3^a,by positivity,?_⟩
  intro n hn m hm j hj
  obtain ⟨A,f,C,size,ok⟩ := h j
  refine ⟨A,f,C,?_,ok⟩
  have aux := rpow_le_rpow (by positivity) (digits_le hp hn hj) ha
  rw [mul_rpow (by norm_num) (by linarith)] at aux
  have le : b * (1+(j:ℝ))^a ≤ m :=
    le_trans (mul_le_mul_of_nonneg_left aux (by linarith : 0 ≤ b)) (by rwa [← mul_assoc])
  exact_mod_cast size.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (p^j)))

lemma eventual_room (a : ℝ) (h : 0 < L) :
    ∀ᶠ n : ℕ in atTop, 4 * ⌈L * (log n)^a⌉₊ + 6 ≤ n := by
  have little := isLittleO_log_rpow_rpow_atTop a (show (0:ℝ) < 1 by norm_num)
  have h₁ := (little.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).def
    (show 0 < 1 / (8 * L) by positivity)
  filter_upwards [h₁,eventually_ge_atTop 20] with n small large
  change ‖log (n:ℝ) ^ a‖ ≤ 1 / (8 * L) * ‖(n:ℝ) ^ (1:ℝ)‖ at small
  rw [Real.rpow_one,Real.norm_of_nonneg (rpow_nonneg (log_natCast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div,one_mul] at small
  have fit := (le_div_iff₀ (by positivity)).mp small
  have round := Nat.ceil_lt_add_one (mul_nonneg h.le (rpow_nonneg (log_natCast_nonneg n) a))
  have big : (20:ℝ) ≤ n := by exact_mod_cast large
  have target : 4 * (⌈L * (log n)^a⌉₊ : ℝ) + 6 ≤ n := by nlinarith only [fit,round,big]
  exact_mod_cast target

end ShiftNet

#print axioms ShiftNet.Fast
#print axioms ShiftNet.digits_le
#print axioms ShiftNet.Fast.estimate
#print axioms ShiftNet.eventual_room
