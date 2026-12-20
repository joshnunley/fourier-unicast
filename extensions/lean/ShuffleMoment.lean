import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

def cross (y : V → ℝ) (i j : V) :=
  ∑ σ : Equiv.Perm V, y (σ i) * y (σ j)

theorem cross_swap (y : V → ℝ) (i j : V) (τ : Equiv.Perm V) :
    cross y (τ i) (τ j) = cross y i j :=
  Equiv.sum_comp (Equiv.mulRight τ) (fun σ => y (σ i)*y (σ j))

theorem diag_weight (y : V → ℝ) (i : V) :
    (Fintype.card V:ℝ) * cross y i i =
      Fintype.card (Equiv.Perm V) * ∑ j, (y j)^2 := by
  have h (j : V) : cross y j j = cross y i i := by
    simpa using cross_swap y i i (Equiv.swap i j)
  calc
    _ = ∑ j, cross y j j := by simp only [h,sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      unfold cross
      rw [sum_comm]
      simp only [← sq,Equiv.sum_comp _ (fun j => (y j)^2),sum_const,card_univ,nsmul_eq_mul]

theorem cross_weight (y : V → ℝ) (h : ∑ j, y j = 0) (i j : V) :
    ((Fintype.card V:ℝ)-1) * cross y i j =
      (if i = j then Fintype.card (Equiv.Perm V) * (∑ k, (y k)^2) else 0) - cross y i i := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,← diag_weight y i,sub_mul,one_mul]
  have b (k) (a : k ∈ univ.erase i) : cross y i k = cross y i j := by
    have n := (mem_erase.mp a).1
    have r := cross_swap y i j (Equiv.swap j k)
    rwa [Equiv.swap_apply_of_ne_of_ne e n.symm,Equiv.swap_apply_left] at r
  have z : ∑ k, cross y i k = 0 := by
    unfold cross
    rw [sum_comm]
    simp only [← mul_sum,Equiv.sum_comp,h,mul_zero,sum_const_zero]
  rw [← Finset.add_sum_erase _ _ (mem_univ i),sum_congr rfl b,
    sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one] at z
  rw [if_neg e]
  linarith

theorem shuffle_square (x y : V → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0) :
    ((Fintype.card V:ℝ)-1) * ∑ σ : Equiv.Perm V, (∑ i, x i*y (σ i))^2 =
      Fintype.card (Equiv.Perm V) * (∑ i, (x i)^2) * ∑ j, (y j)^2 := by
  have q : ∑ σ : Equiv.Perm V, (∑ i, x i*y (σ i))^2 =
      ∑ i, ∑ j, x i*x j*cross y i j := by
    simp only [sq,sum_mul,mul_sum,mul_mul_mul_comm (x _) (y _) (x _) (y _)]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [cross,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun σ _ => by ring
  rw [q,mul_sum]
  conv_rhs => lhs; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  simp only [mul_left_comm ((Fintype.card V:ℝ)-1) (x i*x _),cross_weight y hy,
    mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,← sum_mul,← mul_sum,hx]
  ring

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.cross_swap
#print axioms ShiftNet.Mixing.diag_weight
#print axioms ShiftNet.Mixing.cross_weight
#print axioms ShiftNet.Mixing.shuffle_square
