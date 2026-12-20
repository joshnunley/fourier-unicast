import Asymptotic
import Alphabets

namespace ShiftNet
open Filter Mixing Width Orders

/-- Both constructions use compatible copies of the shared Fourier library.
This is the exact implication required of the all-field dependency. -/
theorem combined
    (spectral : ∀ (F : Type) [Field F], ConvexPlane F) :
    LinearFloor ∧ AdditiveFloor ∧ LinearCount ∧ AdditiveCount ∧ Rare ∧ RareAdditive ∧
    ∀ d : ℝ, 3 ≤ d →
      IsGLB (Achievable d) (1/2) ∧ IsGLB (AlongSequence d) (1/2) ∧
      IsGLB (MaxLoad d) (1/2) ∧ IsGLB (MaxLoadSubsequence d) (1/2) ∧
      ExactLimit (TotalSet d) ∧ ExactLimit (EdgeSet d) := by
  obtain ⟨lin,add,lc,ac⟩ := conclusions spectral
  refine ⟨lin,add,lc,ac,rare lc,rare_additive lc,fun d hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := logarithmic_exponent lin hd
  obtain ⟨h₃,h₄⟩ := maximum_exponent lin hd
  exact ⟨h₁,h₂,h₃,h₄,exact_limits lin hd⟩

end ShiftNet

#print axioms ShiftNet.Orders.delivery_theorem
#print axioms ShiftNet.combined
