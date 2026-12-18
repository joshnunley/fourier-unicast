import Circuit

/-! Two fixed circuits around a shift-dependent diagonal map. Only the values of the local coefficients depend on the shift. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G F A B K : Type} [AddCommGroup G] [CommRing K]

structure Stages (G F A B K : Type) [AddCommGroup G] [CommRing K] where
  forward : Circuit G A F K
  backward : Circuit F B G K
  phase : G → F → K
  shift : ∀ d x g, backward.run (fun f => phase d f * forward.run x f) g = x (g - d)

abbrev Work (F A B : Type) := A ⊕ F ⊕ B
abbrev Address (G S : Type) := G ⊕ S ⊕ G

def firstPos : G ⊕ A → Address G (Work F A B)
  | .inl i => .inl i
  | .inr a => .inr (.inl (.inl a))

def secondPos : F ⊕ B → Address G (Work F A B)
  | .inl f => .inr (.inl (.inr (.inl f)))
  | .inr b => .inr (.inl (.inr (.inr b)))

namespace Stages
variable (S : Stages G F A B K)

def feed (d : G) (x : G → K) (f : F) := S.phase d f * S.forward.run x f

def wires (b : Bool) : Address G (Work F A B) → Address G (Work F A B)
  | .inl i => .inl i
  | .inr (.inl (.inl a)) => firstPos (S.forward.arg b a)
  | .inr (.inl (.inr (.inl f))) => firstPos (S.forward.read f)
  | .inr (.inl (.inr (.inr a))) => secondPos (S.backward.arg b a)
  | .inr (.inr g) => secondPos (S.backward.read g)

def data (d : G) : Address G (Work F A B) → Row G K
  | .inl i => fun x => x i
  | .inr (.inl (.inl a)) => S.forward.val (.inr a)
  | .inr (.inl (.inr (.inl f))) => fun x => S.feed d x f
  | .inr (.inl (.inr (.inr a))) => fun x => S.backward.val (.inr a) (S.feed d x)
  | .inr (.inr g) => fun x => S.backward.run (S.feed d x) g

lemma fst_data (d : G) (w : G ⊕ A) (x : G → K) :
    S.data d (firstPos w) x = S.forward.val w x := by
  cases w with
  | inl i => exact (S.forward.source i x).symm
  | inr a => rfl

lemma snd_data (d : G) (w : F ⊕ B) (x : G → K) :
    S.data d (secondPos w) x = S.backward.val w (S.feed d x) := by
  cases w with
  | inl f => exact (S.backward.source f (S.feed d x)).symm
  | inr b => rfl

lemma valid (d : G) (input : Address G (Work F A B) → G) (home : ∀ i, input (.inl i) = i)
    (w : Address G (Work F A B)) : Ready input S.wires (S.data d) w := by
  have h₁ (x : G ⊕ A) : Ready input S.wires (S.data d) (firstPos x) := by
    refine S.forward.relocate firstPos id ?_ (fun _ _ => rfl) (S.fst_data d) x
    exact fun i => Ready.source _ fun v => by simp only [firstPos,data,home]
  have h₂ (x : F ⊕ B) : Ready input S.wires (S.data d) (secondPos x) := by
    refine S.backward.relocate secondPos (S.feed d) ?_ (fun _ _ => rfl) (S.snd_data d) x
    intro f
    refine (h₁ (S.forward.read f)).scale (fun _ => rfl) (S.phase d f * S.forward.scale f) ?_
    intro y
    rw [S.fst_data]
    exact (mul_assoc _ _ _).symm
  rcases w with i|((a|f|b)|g)
  · exact h₁ (.inl i)
  · exact h₁ (.inr a)
  · exact h₂ (.inl f)
  · exact h₂ (.inr b)
  · refine (h₂ (S.backward.read g)).scale (fun _ => rfl) (S.backward.scale g) ?_
    intro y
    rw [S.snd_data]
    rfl

end Stages
end ShiftNet

#print axioms ShiftNet.Stages
#print axioms ShiftNet.firstPos
#print axioms ShiftNet.secondPos
#print axioms ShiftNet.Stages.feed
#print axioms ShiftNet.Stages.wires
#print axioms ShiftNet.Stages.data
#print axioms ShiftNet.Stages.fst_data
#print axioms ShiftNet.Stages.snd_data
#print axioms ShiftNet.Stages.valid
