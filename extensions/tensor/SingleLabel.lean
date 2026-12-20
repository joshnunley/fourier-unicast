import ThreeLegs

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

def wire (K W : Type) [Field K] [Fintype W] : Raw (Fin 3) K :=
  raw (fun a b : W => fun _ : Unit => delta K a b)

def endpoints (i : Fin 2) : Fin 3 := i.castSucc

def wireGroup (K W : Type) [Field K] [Fintype W] : Raw (Fin 3) K :=
  (Raw.diagonal (Fin 2) K W).group endpoints

/-- A shared width label has no leg at the third site. -/
def present (W : Type) (i : Fin 2) : W ≃ ({j // endpoints j = endpoints i} → W) where
  toFun x _ := x
  invFun f := f ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext j
    have e : j.val = i := Fin.ext (congrArg (@Fin.val 3) j.property)
    exact congrArg f (Subtype.ext e.symm)

def absent (W : Type) : Unit ≃ ({i // endpoints i = 2} → W) where
  toFun _ i := False.elim (by have h := i.property; have e := i.val.isLt;
                                have v : i.val.val = 2 := congrArg Fin.val h; omega)
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := by
    funext i
    have v : i.val.val = 2 := congrArg Fin.val i.property
    omega

theorem wire_eq (K W : Type) [Field K] [Fintype W] :
    ofRaw (wire K W) = ofRaw (wireGroup K W) := by
  let e := atThree (E:=fun i => (wire K W).Leg i ≃ (wireGroup K W).Leg i)
    (present W 0) (present W 1) (absent W)
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  let q : Fin 2 → W := fun i => e (endpoints i) (z (endpoints i)) ⟨i,rfl⟩
  change delta K (q 0) (q 1) = (Raw.diagonal (Fin 2) K W).coeff q
  simp only [Raw.diagonal]
  rw [sum_eq_single (q 1)]
  · have h : q = (fun _ => q 1) ↔ q 0 = q 1 := by
      constructor
      · exact fun a => congrFun a 0
      intro a
      funext i; fin_cases i
      · exact a
      rfl
    simp only [h,delta]
  · intro a _ h
    split
    · rename_i eq
      exact (h (congrFun eq 1).symm).elim
    rfl
  simp

theorem wire_price (P : SpectralPlacementPrices K Plane) (W : Type) [Fintype W]
    (x a b : Plane) :
    P.price (wire K W) ![x,a,b] = dist x a * Real.logb 2 (Fintype.card W) := by
  rw [placed_price_class_eq P _ (wire_eq K W),wireGroup,← P.group,
    placed_diagonal_log_card,P.wire]
  rfl

theorem wire_ne (K W : Type) [Field K] [Fintype W] [Nonempty W] :
    (wire K W).coeff ≠ 0 := by
  let w := Classical.arbitrary W
  intro h
  have z : delta K w w = 0 := congrFun h (coords w w ())
  simp [delta] at z

end ShiftNet.Width

#print axioms ShiftNet.Width.wire_eq
#print axioms ShiftNet.Width.wire_price
#print axioms ShiftNet.Width.wire_ne
