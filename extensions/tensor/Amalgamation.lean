import Converse

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

open ShiftNet.Mixing
variable {B F : Type} [Field B] [Field F] {p : ℕ}


theorem quotient_field (k : Type) [Field k] (B F : Type) [Field B] [Field F]
    [Algebra k B] [Algebra k F] :
    ∃ (T : Type) (_ : Field T), Nonempty (B →+* T) ∧ Nonempty (F →+* T) := by
  let R := TensorProduct k B F
  obtain ⟨M,hm⟩ := Ideal.exists_maximal R
  let l : B →ₐ[k] TensorProduct k B F := Algebra.TensorProduct.includeLeft
  let r : F →ₐ[k] TensorProduct k B F := Algebra.TensorProduct.includeRight
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  exact ⟨_,inferInstance,⟨(Ideal.Quotient.mk M).comp l.toRingHom⟩,
    ⟨(Ideal.Quotient.mk M).comp r.toRingHom⟩⟩

theorem amalgamate (p : ℕ) (B F : Type) [Field B] [Field F] [CharP B p] [CharP F p] :
    ∃ (T : Type) (_ : Field T) (_ : CharP T p), Nonempty (B →+* T) ∧ Nonempty (F →+* T) := by
  have aux : ∃ (T : Type) (_ : Field T), Nonempty (B →+* T) ∧ Nonempty (F →+* T) := by
    rcases CharP.char_is_prime_or_zero B p with h|rfl
    · let : Fact p.Prime := ⟨h⟩
      let := ZMod.algebra B p
      let := ZMod.algebra F p
      exact quotient_field (ZMod p) B F
    let := CharP.charP_to_charZero B
    let := CharP.charP_to_charZero F
    exact quotient_field ℚ B F
  obtain ⟨T,t,⟨l⟩,r⟩ := aux
  refine ⟨T,t,⟨fun n => ?_⟩,⟨l⟩,r⟩
  rw [← CharP.cast_eq_zero_iff B p,← l.injective.eq_iff,map_natCast,map_zero]

end ShiftNet.Width

#print axioms ShiftNet.Width.quotient_field
#print axioms ShiftNet.Width.amalgamate
