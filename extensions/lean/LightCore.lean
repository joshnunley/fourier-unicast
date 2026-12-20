import LightMass
import DemandCore
import Spread

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

open Real

/-- Extract a dense-in-mass rectangular restriction of the marginal.
Every retained entry is small, and no retained endpoint has tiny mass. -/
theorem large_family_core {A : Type} [Fintype A] [Nonempty A] [Nonempty V]
    (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    (hn : 1 < (Fintype.card V:ℝ)) {δ : ℝ} (d : 0 < δ)
    (big : 6*log 2 ≤ δ*log (Fintype.card V))
    (many : (Fintype.card V:ℝ)^(δ*Fintype.card V) ≤ Fintype.card A) :
    ∃ (P : V → V → ℝ) (R C : Finset V),
      (∀ i j, 0 ≤ P i j ∧ P i j ≤ marginal σ i j ∧ P i j ≤ (Fintype.card V:ℝ)^(-(δ/2))) ∧
      (∀ i j, P i j = 0 ∨ P i j = marginal σ i j) ∧
      δ*Fintype.card V/6 ≤ ∑ i ∈ R, ∑ j ∈ C, P i j ∧
      (∀ i ∈ R, δ/12 ≤ ∑ j ∈ C, P i j ∧ (∑ j ∈ C, P i j) ≤ 1) ∧
      (∀ j ∈ C, δ/12 ≤ ∑ i ∈ R, P i j ∧ (∑ i ∈ R, P i j) ≤ 1) := by
  have h := log_le_log (by positivity) many
  rw [log_rpow (by positivity)] at h
  have m := light_mass σ inj hn d big h
  let P := light (marginal σ) δ
  have a := marginal_balanced σ
  have z (i j) : 0 ≤ P i j ∧ P i j ≤ marginal σ i j ∧
      P i j ≤ (Fintype.card V:ℝ)^(-(δ/2)) := by
    unfold P light
    split
    · exact ⟨a.pos _ _,le_rfl,by assumption⟩
    exact ⟨le_rfl,a.pos _ _,by positivity⟩
  obtain ⟨R,C,v,p,q⟩ := prune P (t:=δ/12) (by positivity)
  refine ⟨P,R,C,z,?_,?_,?_,?_⟩
  · intro i j
    unfold P light
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  · exact le_trans (by linarith only [m] :
      δ*Fintype.card V/6 ≤ (∑ i, ∑ j, light (marginal σ) δ i j) -
        2*(δ/12)*Fintype.card V) v
  · intro i hi
    refine ⟨p i hi,(sum_le_sum (s:=C) fun j _ => (z i j).2.1).trans ?_⟩
    exact (sum_le_univ_sum_of_nonneg (a.pos i)).trans_eq (a.rows i)
  intro j hj
  refine ⟨q j hj,(sum_le_sum (s:=R) fun i _ => (z i j).2.1).trans ?_⟩
  exact (sum_le_univ_sum_of_nonneg (fun i => a.pos i j)).trans_eq (a.cols j)

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.large_family_core
