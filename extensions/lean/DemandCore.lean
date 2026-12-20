import ShuffleMoment
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

/-- Maximize mass less a charge for each retained endpoint. Deleting a
low-mass row or column would increase this objective. -/
theorem prune (P : V → V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ R C : Finset V,
      (∑ i, ∑ j, P i j) - 2*t*Fintype.card V ≤ ∑ i ∈ R, ∑ j ∈ C, P i j ∧
      (∀ i ∈ R, t ≤ ∑ j ∈ C, P i j) ∧ (∀ j ∈ C, t ≤ ∑ i ∈ R, P i j) := by
  let f (s : Finset V × Finset V) :=
    (∑ i ∈ s.1, ∑ j ∈ s.2, P i j) - t * (s.1.card + s.2.card:ℝ)
  obtain ⟨⟨R,C⟩,_,h⟩ := exists_max_image univ f univ_nonempty
  refine ⟨R,C,?_,?_,?_⟩
  · have k := h (univ,univ) (mem_univ _)
    simp only [f,card_univ] at k
    linarith [show 0 ≤ t * (R.card + C.card:ℝ) by positivity]
  · intro i hi
    have k := h (R.erase i,C) (mem_univ _)
    simp only [f,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨_,hi⟩),Nat.cast_one] at k
    rw [sum_erase_eq_sub hi] at k
    linarith
  intro j hj
  have k := h (R,C.erase j) (mem_univ _)
  simp only [f,card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),Nat.cast_one] at k
  simp only [sum_erase_eq_sub hj,sum_sub_distrib] at k
  linarith

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.prune
