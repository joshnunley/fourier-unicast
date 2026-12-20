import FixedCharacteristic

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open ShiftNet.Mixing
variable {V I A B : Type} [AddCommGroup A] {k p : ℕ}
variable {G : Links V} {s t : I → V} {c : ℝ}


/-- A family of k scalar coordinates preserved by every additive endomorphism. -/
structure Section (A K : Type) [AddCommGroup A] [Field K] (k : ℕ) where
  pack : (Fin k → K) →+ A
  injective : Function.Injective pack
  stable : ∀ f : A →+ A, ∃ M : Matrix (Fin k) (Fin k) K,
    ∀ x, f (pack x) = pack (M *ᵥ x)

variable (A : Type) [AddCommGroup A] [Fintype A]

theorem prime_section (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card A) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (Section A (ZMod p) k) := by
  let T := AddSubgroup.torsionBy A (p:ℤ)
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card p h
  have hz : a ≠ 0 := by
    intro he
    rw [he,addOrderOf_zero] at ha
    exact (Fact.out : p.Prime).ne_one ha.symm
  have ha' : a ∈ T := AddSubgroup.torsionBy.nsmul_iff.mpr (ha ▸ addOrderOf_nsmul_eq_zero a)
  let : Nontrivial T := ⟨⟨⟨a,ha'⟩,0,fun e => hz (congrArg Subtype.val e)⟩⟩
  let k := Module.finrank (ZMod p) T
  let e := (Module.finBasis (ZMod p) T).equivFun
  let j := T.subtype.comp e.symm.toAddEquiv.toAddMonoidHom
  refine ⟨k,Module.finrank_pos,⟨j,fun _ _ b => e.symm.injective (Subtype.ext b),?_⟩⟩
  intro f
  have invariant (x : T) : f x.val ∈ T := by
    rw [AddSubgroup.torsionBy.nsmul_iff,← map_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp x.property,map_zero]
  let g : T →+ T :=
    ⟨⟨fun x => ⟨f x.val,invariant x⟩,Subtype.ext (map_zero f)⟩,
      fun x y => Subtype.ext (map_add f x.val y.val)⟩
  let u := (e.toLinearMap.comp (g.toZModLinearMap p)).comp e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' u,?_⟩
  intro x
  rw [LinearMap.toMatrix'_mulVec]
  change f (e.symm x).val = (e.symm (e (g (e.symm x)))).val
  rw [e.symm_apply_apply]
  rfl

end ShiftNet.Width

#print axioms ShiftNet.Width.prime_section
