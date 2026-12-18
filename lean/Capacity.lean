import Routing

/-! The capacity needed to route one unit for every ordered pair. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Network
variable {V C : Type} [Fintype V] [Fintype C] {N : Network V C} {cap : ℝ}

lemma far (N : Network V C) (x : V) {r : ℕ}
    (large : 2 * (2 * Fintype.card C + 1)^r ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * r ≤ 2 * ∑ y, N.height x r y := by
  have step (k : ℕ) (hk : k ∈ range r) :
      (Fintype.card V:ℝ) ≤ 2 * ∑ y, N.away x y k := by
    have h := (N.growth x k).trans (Nat.pow_le_pow_right
      (by omega) (mem_range.mp hk).le)
    have eq : (∑ y, N.away x y k) = (↑(Fintype.card V - (N.ball x k).card) : ℝ) := by
      have hh (y : V) : N.away x y k = if y ∈ univ \ N.ball x k then 1 else 0 := by
        by_cases u : y ∈ N.ball x k <;> simp [away,u]
      simp_rw [hh]
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,
        card_sdiff_of_subset (subset_univ _),card_univ]
    rw [eq]
    exact_mod_cast (show Fintype.card V ≤ 2 * (Fintype.card V - (N.ball x k).card) by omega)
  have h := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm,mul_comm (r:ℝ)] at h
  exact h

omit [Fintype C] in
lemma reorder (f : V → V → V → V → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by exact sum_congr rfl fun _ _ => sum_comm

theorem route_lower (q : N.Routing cap) {r : ℕ}
    (large : 2 * (2 * Fintype.card C + 1)^r ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * r ≤ 4 * Fintype.card C * cap := by
  have small (a : V) (_ : a ∈ univ) :
      (Fintype.card V:ℝ) * r ≤ 2 * ∑ b, ∑ i, ∑ j, q.flow a b i j :=
    (N.far a large).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun b _ => q.per_pair a b r) (by norm_num))
  have h := sum_le_sum small
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,reorder] at h
  have h' := sum_le_sum (s := univ) fun i _ => q.per_vertex i
  rw [sum_const,card_univ,nsmul_eq_mul] at h'
  have hp : 0 < (Fintype.card V:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity) large
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,h']

end Network
end ShiftNet

#print axioms ShiftNet.Network.far
#print axioms ShiftNet.Network.reorder
#print axioms ShiftNet.Network.route_lower
