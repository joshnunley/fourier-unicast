import UniversalGroup
import PlaneGeometry

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

/-- Conclusion of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`
at one field. No Fourier or rectangle laws are included here. -/
def ConvexPlane (F : Type) [Field F] : Prop :=
  ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
    ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T)

/-- Blow up a single convex plane. Both rectangle formulas concern the same prices. -/
theorem from_convex {K : Type} [Field K] (hp : ConvexPlane K) : PlaneInput K := by
  obtain ⟨P,hP⟩ := hp
  let Q := tangentPlane P
  have laws : FourierPlaneLaws Q := tangentPlane_fourierPlaneLaws P hP
  refine ⟨Q,laws.flat,?_,?_⟩
  · intro L hL
    exact rectangle_diagonal_price Q laws.flat hL.le (by norm_num)
  intro G _ _ had e L hL
  exact enumerated_fourier_rectanglePrice Q laws had e hL.le

theorem all_of_convex (hc : ∀ (F : Type) [Field F], ConvexPlane F) : AllPlanes :=
  fun F _ => from_convex (hc (AlgebraicClosure F))

end ShiftNet.Width

#print axioms OAI.LinearAlgebra.FiniteFourier.tangentPlane_fourierPlaneLaws
#print axioms OAI.LinearAlgebra.FiniteFourier.rectangle_diagonal_price
#print axioms OAI.LinearAlgebra.FiniteFourier.enumerated_fourier_rectanglePrice
#print axioms ShiftNet.Width.from_convex
#print axioms ShiftNet.Width.all_of_convex

