import Convex
import Sharp

noncomputable section
namespace ShiftNet.Width
open ShiftNet.Mixing Real

/-- Uniform in the graph, degree, block length and field, including infinite fields. -/
abbrev LinearFloor : Prop := ShiftNet.Mixing.LowerLaw

def AdditiveFloor : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [Nontrivial A]
    (V : Type) [Fintype V] [Nonempty V] (G : Links V)
    (d : ℝ), 1 ≤ d → Bound G d → 4 ≤ Fintype.card V →
    ∀ (b : ℕ), 0 < b → ∀ c : ℝ, addExchange A G b c →
      1/(2^116 * log (2*d)) * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ c

def LinearCount : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ deg : ℝ, ∃ cutoff scale : ℝ, 0 < scale ∧
    ∀ (p : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Links V),
      Bound G deg → cutoff ≤ (Fintype.card V:ℝ) →
        ((anyField p G (scale*√(log (Fintype.card V)))).card:ℝ) <
          (Fintype.card V:ℝ)^(δ*Fintype.card V)

def AdditiveCount : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ deg : ℝ, ∃ cutoff scale : ℝ, 0 < scale ∧
    ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Fintype V] [Nonempty V] (G : Links V),
      Bound G deg → cutoff ≤ (Fintype.card V:ℝ) →
        ((sharingPrime p G (scale*√(log (Fintype.card V)))).card:ℝ) <
          (Fintype.card V:ℝ)^(δ*Fintype.card V)

/-- The one upstream input is exactly the conclusion of the pinned every-field
theorem, here restricted to coefficient fields in the bottom type universe. -/
theorem conclusions
    (spectral : ∀ (F : Type) [Field F],
      ∃ P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
        ∀ {I : Type} [Fintype I] (T : OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.{0} I F),
        ConvexOn ℝ Set.univ (P.price T)) :
    LinearFloor ∧ AdditiveFloor ∧ LinearCount ∧ AdditiveCount := by
  have p : AllPlanes := all_of_convex spectral
  refine ⟨?_,?_,fun _ h => characteristic_count p h,fun _ h => additive_count p h⟩
  · intro K _ V _ _ G d hd g big b hb c code
    exact uniform_exchange (p K) hd g big b hb code
  intro A _ _ _ V _ _ G d hd g big b hb c code
  exact uniform_additive p hd g big b hb code

end ShiftNet.Width

#print axioms ShiftNet.Width.conclusions
