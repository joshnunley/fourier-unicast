import Cluster

/-! All three neighbors are distinct, including at channels that fix their vertex. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Cluster
variable {V C : Type} [Fintype C]

lemma long (h : 3 ≤ Fintype.card C) (c : C) :
    c ≠ roundTrip C c ∧ c ≠ (roundTrip C).symm c ∧
      roundTrip C c ≠ (roundTrip C).symm c := by
  have core : roundTrip C (roundTrip C c) ≠ c := by
    intro eq
    have step (x : C) (a : x = c ∨ x = roundTrip C c) :
        roundTrip C x = c ∨ roundTrip C x = roundTrip C c := by
      rcases a with rfl|rfl
      · exact .inr rfl
      · exact .inl eq
    have sub : (univ : Finset C) ⊆ {c,roundTrip C c} := by
      intro x _
      rw [mem_insert,mem_singleton]
      exact round_closed _ step c x (.inl rfl)
    have u := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_univ,card_singleton] at u
    omega
  have neq : c ≠ roundTrip C c := by
    intro e
    apply core
    rw [← e,← e]
  exact ⟨neq,fun e => neq ((roundTrip C).eq_symm_apply.mp e).symm,
    fun e => core ((roundTrip C).eq_symm_apply.mp e)⟩

theorem regular (N : Network V C) (h : 3 ≤ Fintype.card C) (x : Expanded V C) :
    ((graph N).neighbors x).card = 3 := by
  rw [nearby,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  · rcases x with ⟨v,c,_|_⟩ <;>
      simp [spin,mate,(long h c).2.1,Ne.symm (long h c).2.2]
  · rcases x with ⟨v,c,_|_⟩ <;>
      simp [spin,mate,Ne.symm (long h c).1,(long h c).1,(long h c).2.1,
        (long h c).2.2]

end Cluster
end ShiftNet

#print axioms ShiftNet.Cluster.long
#print axioms ShiftNet.Cluster.regular
