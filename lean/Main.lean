import Programs
import Partners
import PrimeGroup3

/-! Apply the upstream prime-kernel theorem over the two specific coefficient rings. All subsequent network statements have no circuit hypothesis. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open OAI.LinearAlgebra.FiniteFourier Real Filter
variable {p : ℕ} [NeZero p] [Fact p.Prime] {K : Type} [CommRing K] {a : ℝ}

lemma inverse_unit (x y : K) (h : x * y = 1) : IsUnit x :=
  ⟨⟨x,y,h,by rw [mul_comm,h]⟩,rfl⟩

theorem supply (R : Radix p K) (z : K) (unit : IsUnit (p : K))
    (sum : ∑ i ∈ range p, z^i = 0) (table : ∀ i j, R.χ i j = z^(i.val*j.val))
    (ha : 1/2 < a) : Fast R a := by
  obtain ⟨B,hB,h⟩ := uniformPrimeKernelBound.{0} p ha
  refine ⟨max B 1,le_max_right _ _,?_⟩
  intro j
  let M := primeTransform p j z
  obtain ⟨s,size,C,mat⟩ := realizableAtMost_complexity M
  obtain ⟨c,hc⟩ := import_program C
  refine ⟨Fin s,inferInstance,c,?_,?_⟩
  · rw [Fintype.card_fin]
    refine (Nat.cast_le.mpr size).trans ((h K unit z sum j).trans ?_)
    rw [Nat.cast_pow,← mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..)
      (by positivity)) (by positivity)
  · unfold Radix.realizes
    rw [hc]
    funext x i
    rw [C.eval_eq_mulVec,mat]
    simp only [M,Matrix.mulVec,dotProduct,primeTransform_apply,Radix.eval,Radix.kernel,table]

lemma fast_two (ha : 1/2 < a) : Fast two a := by
  apply supply two (-1) _ _ _ ha
  · norm_num
    apply inverse_unit _ half
    apply Subtype.ext
    change (2:ℚ) * (1/2) = 1
    norm_num
  · norm_num [sum_range_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [two,binaryTable]

set_option maxHeartbeats 1200000 in
lemma fast_three (ha : 1/2 < a) : Fast three a := by
  apply supply three ⟨0,1⟩ _ _ _ ha
  · rw [Nat.cast_ofNat]
    apply inverse_unit _ (⟨third,0⟩ : Eisenstein)
    apply QuadraticAlgebra.ext <;> apply Subtype.ext <;> norm_num [third,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    · change (3:ℚ) * (1/3) = 1
      norm_num
    · rfl
  · rw [show 3 = 2+1 from rfl,sum_range_succ,sum_range_succ,sum_range_one]
    apply QuadraticAlgebra.ext <;> norm_num [pow_succ]
    · change (1:Thirds) + -1 = 0
      simp
    · rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
      norm_num [three,ternaryTable,pow_succ]

theorem all_pairs_exponent (ha : 1/2 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      (∃ N : Network (Fin n) Combined, (∀ v, (N.neighbors v).card ≤ 20) ∧
        Advantage N a L) ∧
      (∃ N : Network (Population n) Bool, (∀ v, (N.neighbors v).card = 3) ∧
        (∀ v u, N.adjacent v u → v.2.2 ≠ u.2.2) ∧ Advantage N a L ∧ Partners N a L) := by
  obtain ⟨L,hL,h⟩ := exponent (by linarith) (fast_two ha) (fast_three ha)
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 42] with n hn big
  obtain ⟨x,N,reg,bi,adv⟩ := hn
  exact ⟨x,N,reg,bi,adv,partners big adv⟩

end ShiftNet

#print axioms OAI.LinearAlgebra.FiniteFourier.uniformPrimeKernelBound
#print axioms ShiftNet.inverse_unit
#print axioms ShiftNet.supply
#print axioms ShiftNet.fast_two
#print axioms ShiftNet.fast_three
#print axioms ShiftNet.all_pairs_exponent
