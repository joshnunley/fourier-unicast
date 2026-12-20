import RowPrice
import TensorInput4

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

variable {P : SpectralPlacementPrices K Plane} {φ : Point K} {x a b : Plane} {d : ℝ}

variable [Nonempty W] [Nonempty C]

theorem lane_pos (φ : Point K) (W : Type) [Fintype W] [Nonempty W] : 0 < lane φ W := by
  exact NNReal.coe_pos.mpr (one_pos.trans_le (one_le_raw_spectralValue φ _ (wire_ne K W)))

theorem lane_price (p : Priced P φ x a b d) (W : Type) [Fintype W] :
    d * Real.logb 2 (lane φ W) = dist x a * Real.logb 2 (Fintype.card W) :=
  (p _).symm.trans (wire_price P W x a b)

theorem copies_one (C W K : Type) [Field K] :
    copies W (1 : Matrix C C K) = 1 := by
  ext ⟨i,w⟩ ⟨j,v⟩
  by_cases hi : i = j <;> simp [copies,delta,Matrix.one_apply,hi]

theorem all_columns (P : SpectralPlacementPrices K Plane) (f : Flat P)
    (U : Matrix D (C × W) K) (x a b : Plane) :
    P.price (tensor U) ![x,a,b] ≤
    (dist x a + dist x b + dist a b)/2 * Real.logb 2 (Fintype.card C) +
      dist x a * Real.logb 2 (Fintype.card W) := by
  let I : Matrix C C K := 1
  have h : I ≠ 0 := one_ne_zero
  have hr := mul_restricts U (copies W I)
  have hI : U * copies W I = U := by rw [show I = 1 from rfl,copies_one,Matrix.mul_one]
  rw [hI] at hr
  apply (placed_price_mono P ![x,a,b] hr).trans
  rw [placed_price_class_eq P _ ((copies_eq W I).trans (ofRaw_mul _ _).symm),
    placed_price_mul P _ _ _ (listRaw_coeff_ne_zero.mpr h) (wire_ne K W),wire_price]
  exact add_le_add_left (by
    simpa only [triangle_label_price P f,Fintype.card_coe,card_univ] using
      placed_price_mono P ![x,a,b] (listRaw_restricts_supported I univ (by simp))) _

theorem rank_price (P : SpectralPlacementPrices K Plane) (f : Flat P)
    (M : Matrix R (C × W) K) (x a b y : Plane) :
    P.price (tensor M) ![x,a,b] ≤
    (dist y a + dist y b + dist a b)/2 * Real.logb 2 (Fintype.card C) +
      dist y a * Real.logb 2 (Fintype.card W) + dist x y * Real.logb 2 M.rank := by
  obtain ⟨A,U,_,_,hm,_⟩ := matrix_wire_factors M
  have ht := P.transport (tensor U) ![x,a,b] ![y,a,b]
  rw [Real.dist_eq, Fin.sum_univ_three] at ht
  change |P.price (tensor U) ![x,a,b] - P.price (tensor U) ![y,a,b]| ≤
    dist x y * Real.logb 2 (Fintype.card (Fin M.rank)) +
    dist a a * Real.logb 2 (Fintype.card (C × W)) + dist b b * Real.logb 2 (Fintype.card C) at ht
  simp only [dist_self, zero_mul, add_zero,Fintype.card_fin] at ht
  have hd := placed_price_mono P ![x,a,b] (mul_restricts A U)
  rw [← hm] at hd
  apply hd.trans
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) ht)).trans
    (add_le_add_left (all_columns P f U y a b) _)

end ShiftNet.Width

#print axioms ShiftNet.Width.lane_pos
#print axioms ShiftNet.Width.lane_price
#print axioms ShiftNet.Width.copies_one
#print axioms ShiftNet.Width.all_columns
#print axioms ShiftNet.Width.rank_price
