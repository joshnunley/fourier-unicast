import JointResult
import OAI.LinearAlgebra.SpectralBooks.EveryField

namespace ShiftNet
open Mixing Width Orders

/-- Requires the actual proof from the pinned openai/math checkout. -/
theorem full_result :
    LinearFloor ∧ AdditiveFloor ∧ LinearCount ∧ AdditiveCount ∧ Rare ∧ RareAdditive ∧
    ∀ d : ℝ, 3 ≤ d →
      IsGLB (Achievable d) (1/2) ∧ IsGLB (AlongSequence d) (1/2) ∧
      IsGLB (MaxLoad d) (1/2) ∧ IsGLB (MaxLoadSubsequence d) (1/2) ∧
      ExactLimit (TotalSet d) ∧ ExactLimit (EdgeSet d) :=
  combined (fun F _ => OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane F)

theorem permutation_quotas : QuotaLaw :=
  all_quotas (fun F _ => OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane F)

end ShiftNet

#print axioms OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#print axioms ShiftNet.Orders.delivery_theorem
#print axioms ShiftNet.full_result

#print axioms ShiftNet.permutation_quotas
