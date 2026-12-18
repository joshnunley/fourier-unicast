import Stages
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card

/-! Inject the two circuits into equal-size groups. Idle cells carry zero, and every group has its own input and output. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G F A B K : Type} [AddCommGroup G] [CommRing K]
variable {S R : Type}

abbrev Sites (R : Type) := Option (Option R)

def locate (e : S ↪ G × R) : Address G S → Cell G (Sites R)
  | .inl g => (g,none)
  | .inr (.inl s) => ((e s).1,some (some (e s).2))
  | .inr (.inr g) => (g,some none)

omit [AddCommGroup G] in
lemma locate_inj (e : S ↪ G × R) : Function.Injective (locate e) := by
  rintro (i|a|j) (k|b|l) h <;> simp [locate] at h ⊢
  all_goals first | exact h | exact e.injective (Prod.ext h.1 h.2)

namespace Stages
variable (S : Stages G F A B K) (e : Work F A B ↪ G × R)

def placedWires (b : Bool) (v : Cell G (Sites R)) :=
  locate e (S.wires b (Function.invFun (locate e) v))

def placed (d : G) (v : Cell G (Sites R)) : Row G K :=
  if v ∈ Set.range (locate e) then S.data d (Function.invFun (locate e) v) else fun _ => 0

lemma placed_at (d : G) (w : Address G (Work F A B)) :
    S.placed e d (locate e w) = S.data d w := by
  rw [placed,if_pos (Set.mem_range_self w),Function.leftInverse_invFun (locate_inj e) w]

lemma wire_at (b : Bool) (w : Address G (Work F A B)) :
    S.placedWires e b (locate e w) = locate e (S.wires b w) := by
  rw [placedWires,Function.leftInverse_invFun (locate_inj e) w]

theorem placed_live (d : G) (v : Cell G (Sites R)) :
    Ready Prod.fst (S.placedWires e) (S.placed e d) v := by
  by_cases h : v ∈ Set.range (locate e)
  · obtain ⟨w,rfl⟩ := h
    induction S.valid d (fun x => (locate e x).1) (fun _ => rfl) w with
    | source a eq => exact .source _ fun x => by rw [S.placed_at,eq]
    | zero a eq => exact .zero _ fun x => by rw [S.placed_at,eq]
    | gate a b c _ _ eq ih jh =>
      refine .gate _ b c (by rw [S.wire_at]; exact ih) (by rw [S.wire_at]; exact jh) ?_
      intro x
      rw [S.wire_at,S.wire_at,S.placed_at,S.placed_at,S.placed_at,eq]
  · exact .zero _ fun _ => by rw [placed,if_neg h]

def machine : Machine G (Sites R) K where
  arg := S.placedWires e
  value := S.placed e
  output := some none
  eval := S.placed_live e
  shift := by
    intro d g x
    change S.placed e d (locate e (.inr (.inr g))) x = _
    rw [S.placed_at]
    exact S.shift d x g

end Stages
end ShiftNet

#print axioms ShiftNet.locate
#print axioms ShiftNet.locate_inj
#print axioms ShiftNet.Stages.placedWires
#print axioms ShiftNet.Stages.placed
#print axioms ShiftNet.Stages.placed_at
#print axioms ShiftNet.Stages.wire_at
#print axioms ShiftNet.Stages.placed_live
#print axioms ShiftNet.Stages.machine
