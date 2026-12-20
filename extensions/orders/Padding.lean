import Unify
import Mathlib.Analysis.Convex.Birkhoff

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
open ShiftNet.Mixing

variable {V : Type} [Fintype V]

def Traffic (X : V → V → ℚ) :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j ≤ 1) ∧ ∀ j, ∑ i, X i j ≤ 1

private theorem fill_sum (a b : V → ℚ) (ha : ∀ i, 0 ≤ a i) (h : ∑ i, a i = ∑ j, b j) (i : V) :
    ∑ j, a i * b j / (∑ k, a k) = a i := by
  rw [← sum_div,← mul_sum,← h]
  by_cases z : ∑ k, a k = 0
  · have t : a i = 0 := le_antisymm
      ((single_le_sum (f:=a) (fun j _ => ha j) (mem_univ i)).trans_eq z) (ha i)
    simp [t]
  exact mul_div_cancel_right₀ _ z

/-- Rational padding by the outer product of the two deficit vectors. -/
theorem pad {X : V → V → ℚ} (h : Traffic X) :
    ∃ M : Matrix V V ℚ, M ∈ doublyStochastic ℚ V ∧ ∀ i j, X i j ≤ M i j := by
  let r i := 1 - ∑ j, X i j
  let c j := 1 - ∑ i, X i j
  have hr (i) : 0 ≤ r i := sub_nonneg.mpr (h.2.1 i)
  have hc (j) : 0 ≤ c j := sub_nonneg.mpr (h.2.2 j)
  have eq : ∑ i, r i = ∑ j, c j := by
    simp only [r,c,sum_sub_distrib]
    rw [sum_comm (f:=X)]
  let M : Matrix V V ℚ := Matrix.of fun i j => X i j + r i * c j / (∑ k, r k)
  have dom (i j) : X i j ≤ M i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (hr i) (hc j)) (sum_nonneg fun k _ => hr k))
  refine ⟨M,mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (h.1 i j).trans (dom i j),?_,?_⟩,dom⟩
  · intro i
    simp only [M,Matrix.of_apply,sum_add_distrib,fill_sum r c hr eq i]
    exact add_sub_cancel _ _
  intro j
  simp only [M,Matrix.of_apply,sum_add_distrib]
  rw [eq]
  simp_rw [mul_comm _ (c j)]
  rw [fill_sum c r hc eq.symm j]
  exact add_sub_cancel _ _

theorem mixture {X : V → V → ℚ} (h : Traffic X) :
    ∃ w : Equiv.Perm V → ℚ, (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1 ∧
      ∀ i j, X i j ≤ ∑ p, w p * (if p i = j then 1 else 0) := by
  obtain ⟨M,m,d⟩ := pad h
  obtain ⟨w,q,u,e⟩ := exists_eq_sum_perm_of_mem_doublyStochastic m
  refine ⟨w,q,u,fun i j => (d i j).trans_eq ?_⟩
  rw [← e,Matrix.sum_apply]
  simp [Equiv.toPEquiv_apply]

end ShiftNet.Orders

#print axioms ShiftNet.Orders.pad
#print axioms ShiftNet.Orders.mixture
