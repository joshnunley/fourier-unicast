import ShuffleMoment

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

def joined (P Q : V → V → ℝ) (σ : Equiv.Perm V) (i j : V) :=
  ∑ k, P i k * Q (σ k) j

def dev (P : V → V → ℝ) (i j : V) := P i j - (Fintype.card V:ℝ)⁻¹

def variance (P : V → V → ℝ) := ∑ i, ∑ j, (dev P i j)^2

structure Balanced (P : V → V → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  cols : ∀ j, ∑ i, P i j = 1

variable {P Q : V → V → ℝ}

theorem Balanced.join (p : Balanced P) (q : Balanced Q) (σ : Equiv.Perm V) :
    Balanced (joined P Q σ) where
  pos i j := sum_nonneg fun k _ => mul_nonneg (p.pos i k) (q.pos _ j)
  rows i := by
    unfold joined
    rw [sum_comm]
    simp only [← mul_sum,q.rows,mul_one,p.rows]
  cols j := by
    unfold joined
    rw [sum_comm]
    simp only [← sum_mul,p.cols,one_mul,Equiv.sum_comp σ (fun i => Q i j),q.cols]

theorem Balanced.dev_row (p : Balanced P) (i : V) : ∑ j, dev P i j = 0 := by
  let _ : Nonempty V := ⟨i⟩
  simp only [dev,sum_sub_distrib,p.rows,sum_const,card_univ,nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity : (Fintype.card V:ℝ) ≠ 0),sub_self]

theorem Balanced.dev_col (p : Balanced P) (i : V) : ∑ j, dev P j i = 0 := by
  let _ : Nonempty V := ⟨i⟩
  simp only [dev,sum_sub_distrib,p.cols,sum_const,card_univ,nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity : (Fintype.card V:ℝ) ≠ 0),sub_self]

theorem Balanced.join_dev (p : Balanced P) (q : Balanced Q) (σ : Equiv.Perm V) (i j : V) :
    dev (joined P Q σ) i j = ∑ k, dev P i k * dev Q (σ k) j := by
  have e (k) : dev P i k * dev Q (σ k) j = P i k * Q (σ k) j -
      P i k * (Fintype.card V:ℝ)⁻¹ - (Fintype.card V:ℝ)⁻¹ * dev Q (σ k) j := by
    unfold dev
    ring
  simp only [e,sum_sub_distrib,← sum_mul,← mul_sum,Equiv.sum_comp σ (fun k => dev Q k j),
    q.dev_col,mul_zero,sub_zero,p.rows,one_mul]
  rfl

set_option maxHeartbeats 520000 in
theorem Balanced.shuffle_total (p : Balanced P) (q : Balanced Q) :
    ((Fintype.card V:ℝ)-1) * ∑ σ : Equiv.Perm V, variance (joined P Q σ) =
      Fintype.card (Equiv.Perm V) * variance P * variance Q := by
  have e (i j : V) :
      ((Fintype.card V:ℝ)-1) * ∑ σ : Equiv.Perm V, (dev (joined P Q σ) i j)^2 =
        Fintype.card (Equiv.Perm V) * (∑ k, (dev P i k)^2) * ∑ l, (dev Q l j)^2 := by
    simp only [p.join_dev q]
    exact shuffle_square (dev P i) (fun k => dev Q k j) (p.dev_row i) (q.dev_col j)
  unfold variance
  conv_lhs => rhs; rw [sum_comm]
  conv_rhs => lhs; rw [mul_sum]
  conv_rhs => rw [sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  conv_lhs => rhs; rw [sum_comm]
  rw [mul_sum]
  simp only [e,← mul_sum]
  conv_rhs => rhs; rw [sum_comm]

theorem Balanced.pick (p : Balanced P) (q : Balanced Q) :
    ∃ σ : Equiv.Perm V, ((Fintype.card V:ℝ)-1) * variance (joined P Q σ) ≤
      variance P * variance Q := by
  by_contra! bad
  have w := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun σ _ => bad σ)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,p.shuffle_total q,mul_assoc] at w
  exact (lt_irrefl _ w)

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Balanced.join
#print axioms ShiftNet.Mixing.Balanced.dev_row
#print axioms ShiftNet.Mixing.Balanced.dev_col
#print axioms ShiftNet.Mixing.Balanced.join_dev
#print axioms ShiftNet.Mixing.Balanced.shuffle_total
#print axioms ShiftNet.Mixing.Balanced.pick
