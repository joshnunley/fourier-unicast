import SingleLabel

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

def block (M : Matrix R (C × W) K) (i : R) (j : C × W) (u : C) :=
  if j.1 = u then M i j else 0

abbrev tensor (M : Matrix R (C × W) K) := raw (block M)

def copies (W : Type) (M : Matrix R C K) : Matrix (R × W) (C × W) K :=
  Matrix.of (fun i j => M i.1 j.1 * delta K i.2 j.2)

def stub (C : Type) : C ≃ C × Unit where
  toFun c := (c,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := rfl

theorem copies_eq (W : Type) [Fintype W] (M : Matrix R C K) :
    ofRaw (tensor (copies W M)) = ofRaw (listRaw M) * ofRaw (wire K W) := by
  let e := atThree (E:=fun i => (tensor (copies W M)).Leg i ≃ ((listRaw M).mul (wire K W)).Leg i)
    (Equiv.refl (R × W)) (Equiv.refl (C × W)) (stub C)
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  let x : R × W := z 0
  let y : C × W := z 1
  let b : C := z 2
  change (if y.1 = b then M x.1 y.1 * delta K x.2 y.2 else 0) =
    (if y.1 = b then M x.1 y.1 else 0) * delta K x.2 y.2
  split <;> simp

def value (φ : Point K) (M : Matrix R (C × W) K) := φ.val (ofRaw (tensor M))

theorem copies_value (φ : Point K) (W : Type) [Fintype W] (M : Matrix R C K) :
    value φ (copies W M) = listValue φ M * φ.val (ofRaw (wire K W)) := by
  rw [value,copies_eq]
  exact map_mul (normalizedSpectrum.toRingHom φ) _ _

theorem value_zero (φ : Point K) : value φ (0 : Matrix R (C × W) K) = 0 := by
  have z : (tensor (0 : Matrix R (C × W) K)).coeff = 0 := by
    funext x
    change (if (x 1 : C × W).1 = x 2 then (0:K) else 0) = 0
    exact ite_self _
  exact (congrArg φ.val ((ofRaw_eq_zero_iff _).mpr z)).trans φ.2.1

abbrev dataOf (M : Matrix R (C × W) K) : ((i : Fin 3) → Legs R (C × W) C i) → K :=
  (tensor M).coeff

theorem value_add (φ : Point K) (M N : Matrix R (C × W) K) :
    value φ (M + N) ≤ value φ M + value φ N := by
  have e : dataOf (M+N) = dataOf M + dataOf N := by
    have h (x : R) (y : C × W) (b : C) : block (M+N) x y b = block M x y b + block N x y b := by
      unfold block
      split <;> simp
    exact funext fun x => h (x 0) (x 1) (x 2)
  have q : (tensor (M+N)).Restricts ((tensor M).add (tensor N)) := by
    change Crossing.IsRestriction (dataOf (M+N))
      (sumCoeff (dataOf M) (dataOf N))
    rw [e]
    exact ordinary_add_restricts _ _
  simpa only [value,ofRaw_add,φ.2.2.2.1] using φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr q)

theorem value_sum (φ : Point K) (M : D → Matrix R (C × W) K) :
    value φ (∑ i, M i) ≤ ∑ i, value φ (M i) := by
  suffices h : ∀ s : Finset D, value φ (∑ i ∈ s, M i) ≤ ∑ i ∈ s, value φ (M i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [value_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (value_add _ _ _).trans (add_le_add le_rfl ih)

end ShiftNet.Width

#print axioms ShiftNet.Width.copies_eq
#print axioms ShiftNet.Width.copies_value
#print axioms ShiftNet.Width.value_zero
#print axioms ShiftNet.Width.value_add
#print axioms ShiftNet.Width.value_sum
