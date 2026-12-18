import Stages
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Multiply frequency f by its character at d between the two transforms. The output at g comes from g minus d. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G F A B K : Type} [AddCommGroup G] [CommRing K] [Fintype G]

structure Transform (G F A B K : Type) [AddCommGroup G] [Fintype G] [CommRing K] where
  forward : Circuit G A F K
  backward : Circuit F B G K
  χ : F → G → K
  add : ∀ f g d, χ f (g + d) = χ f g * χ f d
  formula : ∀ x f, forward.run x f = ∑ g, χ f g * x g
  invert : ∀ x, backward.run (forward.run x) = x

namespace Transform
variable (T : Transform G F A B K)

lemma translate (d : G) (x : G → K) :
    (fun f => T.χ f d * T.forward.run x f) = T.forward.run (fun g => x (g - d)) := by
  ext f
  rw [T.formula,T.formula,mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun g => ?_
  change T.χ f d * (T.χ f g * x g) = T.χ f (g + d) * x (g + d - d)
  rw [add_sub_cancel_right,T.add]
  ring

def stages : Stages G F A B K where
  forward := T.forward
  backward := T.backward
  phase d f := T.χ f d
  shift d x g := by rw [T.translate d x,T.invert]

end Transform
end ShiftNet

#print axioms ShiftNet.Transform
#print axioms ShiftNet.Transform.translate
#print axioms ShiftNet.Transform.stages
