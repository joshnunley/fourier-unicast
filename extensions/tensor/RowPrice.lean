import BlockSublevel

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

variable {P : SpectralPlacementPrices K Plane} {φ : Point K} {x a b : Plane} {d : ℝ}

abbrev Flat (P : SpectralPlacementPrices K Plane) :=
  ∀ s (hs : Finset.Nonempty s), P.diagonal s = meanWidth s hs

def lane (φ : Point K) (W : Type) [Fintype W] : ℝ := φ.val (ofRaw (wire K W))


def row (M : Matrix (R × W) (C × W) K) (z : R) : Matrix (R × W) (C × W) K :=
  Matrix.of fun i j => if i.1 = z then M i j else 0

def indicator (K : Type) [Field K] (s : Finset C) : Matrix (Fin 1) C K :=
  Matrix.of fun _ j => if j ∈ s then 1 else 0

theorem row_restricts (M : Matrix (R × W) (C × W) K) (z : R) (s : Finset C)
    (hs : ∀ u j, j.1 ∉ s → M (z,u) j = 0) :
    (tensor (row M z)).Restricts (tensor (copies W (indicator K s))) := by
  apply restrict_three (fun (i : R × W) (t : Fin 1 × W) =>
    if i.1 = z then delta K i.2 t.2 else 0)
    (fun (j : C × W) (u : C × W) => if j.1 = u.1 then M (z,u.2) j else 0) (delta K)
  rintro ⟨i,w⟩ ⟨j,v⟩ k
  by_cases hi : i = z
  · subst i
    by_cases hj : j ∈ s
    · simp [Fintype.sum_prod_type,block,copies,row,indicator,delta,ite_mul,mul_ite,hj]
    · simp [block,copies,row,indicator,delta,mul_ite,
        hs _ (j,v) hj]
  simp [block,row,hi]


theorem row_price (p : Priced P φ x a b d) (f : Flat P) (hd : 0 < d)
    (M : Matrix (R × W) (C × W) K) (z : R) (s : Finset C)
    (hs : ∀ u j, j.1 ∉ s → M (z,u) j = 0) :
    (value φ (row M z) : ℝ) ≤ (s.card : ℝ) ^ (dist a b/d) * lane φ W := by
  have h := listValue_single_le P f φ p.lists hd (1 : Matrix (Fin 1) (Fin 1) K)
    (indicator K s) s (by intro i j hj; simp [indicator,hj])
  rw [Matrix.one_mul] at h
  have m : value φ (row M z) ≤ value φ (copies W (indicator K s)) :=
    φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (row_restricts M z s hs))
  rw [copies_value] at m
  exact (NNReal.coe_le_coe.mpr m).trans (mul_le_mul_of_nonneg_right h (NNReal.coe_nonneg _))

theorem sparse_price (p : Priced P φ x a b d) (f : Flat P) (hd : 0 < d)
    (M : Matrix (R × W) (C × W) K) (s : R → Finset C)
    (hs : ∀ z u j, j.1 ∉ s z → M (z,u) j = 0) {r : ℝ}
    (hr : ∀ i, ((s i).card : ℝ) ≤ r) :
    (value φ M : ℝ) ≤ Fintype.card R * (r ^ (dist a b/d) * lane φ W) := by
  have e : ∑ z, row M z = M := by
    ext i j
    simp [Matrix.sum_apply,row]
  have h := value_sum φ (row M)
  rw [e] at h
  refine (NNReal.coe_le_coe.mpr h).trans ?_
  rw [NNReal.coe_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  exact (row_price p f hd M i _ (hs i)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hr i)
      (div_nonneg dist_nonneg hd.le)) (NNReal.coe_nonneg _))

end ShiftNet.Width

#print axioms ShiftNet.Width.row_restricts
#print axioms ShiftNet.Width.row_price
#print axioms ShiftNet.Width.sparse_price
