import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a radix power and an integral number of slots for each requested population. -/

noncomputable section
open scoped Classical
namespace ShiftNet


theorem fit {p m n : ℕ} (hp : 1 < p) (hs : p ≤ 3) (hn : 4*m+6 ≤ n) :
    ∃ j k : ℕ, p^j ≤ n ∧ 2*m+1 ≤ k ∧ k+2 ≤ 6*m+9 ∧
      2*p^j*(k+2) ≤ n ∧ n ≤ 2*(2*p^j*(k+2)) := by
  let D := 4*m+6
  have hd : 0 < D := by unfold D; omega
  let j := Nat.log p (n / D)
  have h₁ : p^j * D ≤ n := (Nat.le_div_iff_mul_le hd).mp
    (Nat.pow_log_le_self p (Nat.div_pos hn hd).ne')
  have h₂ : n < p^(j+1) * D := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_pow_succ_log_self hp _)
  rw [pow_succ] at h₂
  let q := 2*p^j
  have hq : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have l : 2*m+3 ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by
    unfold D at h₁
    unfold q
    nlinarith only [h₁])
  have u : n / q < 6*m+9 := (Nat.div_lt_iff_lt_mul hq).mpr (by
    apply lt_of_lt_of_le h₂
    have aux := Nat.mul_le_mul_right D (Nat.mul_le_mul_left (p^j) hs)
    unfold D at aux ⊢
    unfold q
    nlinarith only [aux])
  refine ⟨j,n / q - 2,?_,by omega,by omega,?_,?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ hd) h₁
  · rw [Nat.sub_add_cancel (show 2 ≤ n / q by omega),mul_comm]
    exact Nat.div_mul_le_self _ _
  · rw [Nat.sub_add_cancel (show 2 ≤ n / q by omega)]
    apply (Nat.lt_mul_div_succ n hq).le.trans
    change q * _ ≤ 2 * (q * (n/q))
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left q (by omega)

end ShiftNet

#print axioms ShiftNet.fit
