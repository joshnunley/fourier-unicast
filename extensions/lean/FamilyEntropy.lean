import DemandMix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

open Real
variable {A : Type} [Fintype A] [Nonempty A]

def marginal (σ : A → Equiv.Perm V) (i j : V) :=
  (Fintype.card A:ℝ)⁻¹ * ∑ a, if σ a i = j then (1:ℝ) else 0

omit [Nonempty A] in
theorem marginal_average (σ : A → Equiv.Perm V) (i : V) (g : V → ℝ) :
    ∑ j, marginal σ i j * g j = (Fintype.card A:ℝ)⁻¹ * ∑ a, g (σ a i) := by
  simp only [marginal,mul_assoc,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm]
  simp

theorem marginal_balanced (σ : A → Equiv.Perm V) : Balanced (marginal σ) where
  pos i j := by unfold marginal; positivity
  rows i := by
    simpa [mul_inv_cancel₀ (by positivity : (Fintype.card A:ℝ) ≠ 0),
      inv_mul_cancel₀ (by positivity : (Fintype.card A:ℝ) ≠ 0)] using
        marginal_average σ i (fun _ => 1)
  cols j := by
    simp only [marginal,← mul_sum]
    rw [sum_comm]
    have q (a : A) : (∑ i, if σ a i = j then (1:ℝ) else 0) = 1 := by
      rw [Equiv.sum_comp (σ a) (fun i => if i = j then (1:ℝ) else 0)]
      simp
    simp only [q,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀
      (by positivity : (Fintype.card A:ℝ) ≠ 0)]

omit [Nonempty A] in
theorem product_budget (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    {B : V → V → ℝ} (pos : ∀ i j, 0 < B i j) (row : ∀ i, ∑ j, B i j ≤ 1) :
    ∑ a, ∏ i, B i (σ a i) ≤ 1 := by
  let f : A → V → V := fun a i => σ a i
  have hi : Function.Injective f := fun _ _ h => inj (Equiv.ext (congrFun h))
  calc
    _ = ∑ g ∈ univ.image f, ∏ i, B i (g i) := (sum_image (f:=fun g => ∏ i, B i (g i))
      (s:=univ) hi.injOn).symm
    _ ≤ ∑ g : V → V, ∏ i, B i (g i) :=
      sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => (pos _ _).le
    _ = ∏ i, ∑ j, B i j := by
      rw [prod_univ_sum (κ:=fun _ => V) (fun _ => univ) B,Fintype.piFinset_univ]
    _ ≤ 1 := prod_le_one (fun _ _ => sum_nonneg (fun _ _ => (pos _ _).le)) (fun i _ => row i)

/-- A rowwise product distribution gives an upper bound on the logarithm of
the family size. Strictly positive auxiliary weights avoid any log-zero case. -/
theorem log_family (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    {B : V → V → ℝ} (pos : ∀ i j, 0 < B i j) (row : ∀ i, ∑ j, B i j ≤ 1) :
    log (Fintype.card A) + ∑ i, ∑ j, marginal σ i j * log (B i j) ≤ 0 := by
  let n := (Fintype.card A:ℝ)
  have hn : 0 < n := by unfold n; positivity
  have l (a : A) : log n + ∑ i, log (B i (σ a i)) ≤ n * (∏ i, B i (σ a i)) - 1 := by
    have g : 0 < ∏ i, B i (σ a i) := prod_pos (fun i _ => pos i _)
    rw [← log_prod (fun i _ => (pos i (σ a i)).ne'),← log_mul hn.ne' g.ne']
    exact log_le_sub_one_of_pos (mul_pos hn g)
  have w := sum_le_sum (s:=univ) (fun a _ => l a)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← mul_sum] at w
  have k := mul_le_mul_of_nonneg_left (product_budget σ inj pos row) hn.le
  have u (i) := marginal_average σ i (fun j => log (B i j))
  simp only [u,← mul_sum]
  rw [sum_comm]
  change log n + n⁻¹ * _ ≤ 0
  rw [← div_eq_inv_mul,← le_neg_iff_add_nonpos_left,div_le_iff₀ hn]
  change n * log n + _ ≤ _ - n at w
  linarith

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.marginal_average
#print axioms ShiftNet.Mixing.marginal_balanced
#print axioms ShiftNet.Mixing.product_budget
#print axioms ShiftNet.Mixing.log_family
