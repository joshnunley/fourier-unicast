import Capacity
import Mathlib.Algebra.Group.Equiv.Basic

/-! Choose distant communicating pairs, with no shared terminals, by averaging a cyclic list of matchings. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Network
variable {V : Type} {k r : ℕ} (N : Network V Bool)

lemma target_distance (t : Fin k ↪ V) (x : V) (large : 2*5^r ≤ k) :
    (k:ℝ) * r ≤ 2 * ∑ j, N.height x r (t j) := by
  have step (i : ℕ) (hi : i ∈ range r) :
      (k:ℝ) ≤ 2 * ∑ j, N.away x (t j) i := by
    let bad := univ.filter (fun j => t j ∈ N.ball x i)
    have sz : bad.card ≤ 5^r := by
      rw [← card_image_of_injective bad t.injective]
      have sub : bad.image t ⊆ N.ball x i := by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hj).2
      have g := N.growth x i
      rw [Fintype.card_bool] at g
      exact (card_le_card sub).trans (g.trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le))
    have eq (j : Fin k) : N.away x (t j) i = if j ∈ univ \ bad then 1 else 0 := by
      by_cases h : t j ∈ N.ball x i <;> simp [away,bad,h]
    simp_rw [eq]
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset
      (subset_univ _),card_univ,Fintype.card_fin]
    exact_mod_cast (show k ≤ 2 * (k - bad.card) by omega)
  have h := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm,mul_comm (r:ℝ)] at h
  exact h

lemma separated (s : Fin k → V) (t : Fin k ↪ V) (large : 2*5^r ≤ k) :
    ∃ π : Equiv.Perm (Fin k), (k:ℝ) * r ≤ 2 * ∑ i, N.height (s i) r (t (π i)) := by
  have pos : 0 < k := lt_of_lt_of_le (by positivity) large
  let _ : NeZero k := ⟨pos.ne'⟩
  let f (d : Fin k) := 2 * ∑ i, N.height (s i) r (t (d+i))
  obtain ⟨d,_,top⟩ := exists_max_image univ f univ_nonempty
  refine ⟨Equiv.addLeft d,?_⟩
  change (k:ℝ) * r ≤ f d
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0 < (k:ℝ))
  calc
    _ = ∑ _i : Fin k, (k:ℝ) * r := by simp
    _ ≤ ∑ i : Fin k, 2 * ∑ j, N.height (s i) r (t j) :=
      sum_le_sum fun i _ => N.target_distance t (s i) large
    _ = ∑ d, f d := by
      unfold f
      rw [← mul_sum,← mul_sum,sum_comm (f := fun d i => N.height (s i) r (t (d+i)))]
      exact congrArg (2 * ·) (sum_congr rfl fun i _ =>
        (Equiv.sum_comp (Equiv.addRight i) (fun j => N.height (s i) r (t j))).symm)
    _ ≤ ∑ _d : Fin k, f d := sum_le_sum top
    _ = _ := by simp

end Network
end ShiftNet

#print axioms ShiftNet.Network.target_distance
#print axioms ShiftNet.Network.separated
