import Conclusions

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Width
open ShiftNet.Mixing Real

/-- An elementary factorial estimate suffices for an explicit probability bound. -/
theorem factorial_estimate {n : ℕ} {t : ℝ} (hn : 0 < (n:ℝ)) (ht : 1 ≤ log n * t) :
    (n:ℝ)^((1-t)*n) ≤ n.factorial := by
  apply le_of_mul_le_mul_left _ (exp_pos (n:ℝ))
  have he : exp n ≤ (n:ℝ)^(t*n) := by
    rw [rpow_def_of_pos hn,mul_comm t,← mul_assoc,mul_right_comm]
    exact exp_le_exp.mpr (by nlinarith)
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^((1-t)*n))).trans
  rw [← rpow_add hn,show t*(n:ℝ)+(1-t)*n = n by ring,rpow_natCast]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (pow_div_factorial_le_exp _ hn.le n)

/-- Union of all permutations feasible in some field whose characteristic is in S. -/
def menu {V : Type} [Fintype V] (S : Finset ℕ) (G : Links V) (L : ℝ) :=
  S.biUnion fun p => anyField p G L

theorem menu_count {V : Type} [Fintype V] [Nonempty V] {G : Links V} {L t : ℝ}
    (S : Finset ℕ)
    (h : ∀ p, ((anyField p G L).card:ℝ) < (Fintype.card V:ℝ)^(t*Fintype.card V)) :
    ((menu S G L).card:ℝ) ≤ S.card * (Fintype.card V:ℝ)^(t*Fintype.card V) := by
  let A := (Fintype.card V:ℝ)^(t*Fintype.card V)
  have q : ((menu S G L).card:ℝ) ≤ ∑ p ∈ S, ((anyField p G L).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply q.trans
  apply (sum_le_sum (fun p _ => (h p).le)).trans_eq
  rw [sum_const,nsmul_eq_mul]

theorem factorial_tail {n : ℕ} {t x y : ℝ}
    (hn : 0 < (n:ℝ)) (ht : 1 ≤ log n * t)
    (hs : x ≤ (n:ℝ)^(t*n)) (hy : y ≤ x*(n:ℝ)^(t*n)) :
    y / (n.factorial:ℝ) ≤ (n:ℝ)^((3*t-1)*n) := by
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (factorial_estimate hn ht) (by positivity))
  apply hy.trans
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^(t*n))).trans_eq
  rw [← rpow_add hn,← rpow_add hn]
  congr 1
  ring

end ShiftNet.Width

#print axioms ShiftNet.Width.factorial_estimate
#print axioms ShiftNet.Width.menu_count
#print axioms ShiftNet.Width.factorial_tail
