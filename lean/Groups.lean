import Scaled
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Sum

/-! Replace a network vertex by one or two agents. Every group has one representative, and either slot can be used as a terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V W : Type}

structure Groups (V W : Type) where
  core : V ↪ W
  owner : W → V
  slot : V → Bool → W
  home : ∀ v, owner (core v) = v
  correct : ∀ v b, owner (slot v b) = v
  covers : ∀ w, ∃ v b, slot v b = w

def Groups.make {D : Type} (e : V ⊕ D ≃ W) (i : D ↪ V) : Groups V W where
  core := ⟨fun v => e (.inl v),fun _ _ h => Sum.inl.inj (e.injective h)⟩
  owner w := Sum.elim id i (e.symm w)
  slot v b := if h : b = true ∧ ∃ x, i x = v then e (.inr h.2.choose) else e (.inl v)
  home v := by
    change Sum.elim id i (e.symm (e (.inl v))) = v
    rw [e.symm_apply_apply]
    rfl
  correct v b := by
    split
    · rename_i h
      simpa using h.2.choose_spec
    · simp
  covers w := by
    obtain ⟨v,rfl⟩ := e.surjective w
    cases v with
    | inl v => exact ⟨v,false,by simp⟩
    | inr x =>
      refine ⟨i x,true,?_⟩
      split
      · rename_i h
        exact congrArg (fun y => e (.inr y)) (i.injective h.2.choose_spec)
      · rename_i h
        exact (h ⟨rfl,x,rfl⟩).elim

theorem groups_exist [Fintype V] [Fintype W] (lo : Fintype.card V ≤ Fintype.card W)
    (hi : Fintype.card W ≤ 2 * Fintype.card V) : Nonempty (Groups V W) := by
  let D := Fin (Fintype.card W - Fintype.card V)
  have hm : Fintype.card D = Fintype.card W - Fintype.card V := Fintype.card_fin _
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card V by omega)
  exact ⟨Groups.make (Fintype.equivOfCardEq (by rw [Fintype.card_sum]; omega)) i⟩

end ShiftNet

#print axioms ShiftNet.Groups
#print axioms ShiftNet.Groups.make
#print axioms ShiftNet.groups_exist
