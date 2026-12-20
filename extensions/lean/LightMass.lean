import FamilyEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

open Real
variable {A : Type} [Fintype A] [Nonempty A] [Nonempty V] {δ : ℝ}

def light (P : V → V → ℝ) (δ : ℝ) (i j : V) :=
  if P i j ≤ (Fintype.card V:ℝ)^(-(δ/2)) then P i j else 0

theorem entropy_entry {n x : ℝ} (hn : 1 < n) (d : 0 ≤ δ) (a : 0 ≤ x) :
    - (x * log ((x + n⁻¹) / 2)) ≤
      x * (log 2 + (δ/2)*log n) + (if x ≤ n^(-(δ/2)) then x else 0) * log n := by
  have p := zero_lt_one.trans hn
  have h := log_pos hn
  have q : 0 < x + n⁻¹ := by positivity
  rw [log_div q.ne' (by norm_num : (2:ℝ) ≠ 0)]
  split
  · have v := log_le_log (inv_pos.mpr p) (le_add_of_nonneg_left a)
    rw [log_inv] at v
    have u : 0 ≤ δ/2 * log n := by positivity
    nlinarith [mul_nonneg a u,mul_le_mul_of_nonneg_left v a]
  · rename_i z
    have v := log_le_log (rpow_pos_of_pos p (-(δ/2)))
      ((le_of_not_ge z).trans (le_add_of_nonneg_right (inv_nonneg.mpr p.le)))
    rw [log_rpow p] at v
    nlinarith [mul_le_mul_of_nonneg_left v a]

theorem light_mass (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    (hn : 1 < (Fintype.card V:ℝ)) (d : 0 < δ)
    (big : 6*log 2 ≤ δ*log (Fintype.card V))
    (many : δ * Fintype.card V * log (Fintype.card V) ≤ log (Fintype.card A)) :
    δ * Fintype.card V / 3 ≤ ∑ i, ∑ j, light (marginal σ) δ i j := by
  let n := (Fintype.card V:ℝ)
  let P := marginal σ
  let B (i j) := (P i j + n⁻¹)/2
  have p : Balanced P := marginal_balanced σ
  have g : 0 < n := zero_lt_one.trans hn
  have pos (i j) : 0 < B i j := by
    have := p.pos i j
    unfold B
    positivity
  have row (i) : ∑ j, B i j ≤ 1 := by
    simp only [B,div_eq_mul_inv,← sum_mul,sum_add_distrib,p.rows,sum_const,card_univ,nsmul_eq_mul]
    change (1+n*n⁻¹)*(2:ℝ)⁻¹ ≤ 1
    rw [mul_inv_cancel₀ g.ne']
    norm_num
  have y := log_family σ inj pos row
  have w (i) : - (∑ j, P i j * log (B i j)) ≤
      log 2 + (δ/2)*log n + (∑ j, light P δ i j) * log n := by
    have z := sum_le_sum (s:=univ) fun j _ => entropy_entry hn d.le (p.pos i j)
    rw [sum_neg_distrib,sum_add_distrib,← sum_mul,← sum_mul,p.rows,one_mul] at z
    exact z
  have s := sum_le_sum (s:=univ) fun i _ => w i
  rw [sum_neg_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at s
  have t : log (Fintype.card A) ≤
      n*(log 2+δ/2*log n)+(∑ i, ∑ j, light P δ i j)*log n :=
    (le_neg_iff_add_nonpos_right.mpr y).trans s
  apply le_of_mul_le_mul_right _ (log_pos hn)
  change δ*n/3*log n ≤ (∑ i, ∑ j, light P δ i j)*log n
  change δ*n*log n ≤ _ at many
  change 6*log 2 ≤ δ*log n at big
  linarith [mul_le_mul_of_nonneg_left big g.le]

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.entropy_entry
#print axioms ShiftNet.Mixing.light_mass
