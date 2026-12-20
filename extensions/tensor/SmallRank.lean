import Midpoint

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

variable {P : SpectralPlacementPrices K Plane} {φ : Point K} {x a b : Plane} {d : ℝ}

variable [Nonempty W] [Nonempty R]
abbrev rows (R : Type) [Fintype R] : ℝ := Fintype.card R
abbrev height (R : Type) [Fintype R] := batchHeight (Real.logb 2 (rows R))
abbrev large (R : Type) [Fintype R] : Prop := 1000 ≤ Real.sqrt (Real.logb 2 (rows R))

def Wide (P : SpectralPlacementPrices K Plane) (φ : Point K) (R : Type) [Fintype R] :=
  Priced P φ batchCenter (rectangleSites (height R) 1 0) (rectangleSites (height R) 1 2)
    (batchTriangle (height R))


theorem small_rank (f : Flat P) (p : Wide P φ R) (hm : large R)
    (M : Matrix D ((R ⊕ R) × W) K)
    (hr : (M.rank : ℝ) ≤ rows R * rows W / 2^100) :
    (value φ M : ℝ) ≤ rows R / 128 * lane φ W := by
  have hn : 0 < rows R := by unfold rows; positivity
  have hk : 0 < rows W := by unfold rows; positivity
  have ht := lane_pos φ W
  by_cases hz : M = 0
  · rw [hz,value_zero,NNReal.coe_zero]
    positivity
  have hrpos : 0 < M.rank := by
    by_contra! he
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he :
      Module.finrank K (LinearMap.range M.mulVecLin) = 0)
    apply hz
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact LinearMap.range_eq_bot.mp hbot
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < M.rank by positivity) hr
  rw [Real.logb_div (by positivity) (by positivity),Real.logb_pow,
    Real.logb_mul hn.ne' hk.ne'] at hlog
  norm_num at hlog
  let L := height R
  have s := batch_scale_bounds hm
  have hd : 0 < batchTriangle L := lt_of_lt_of_le (by norm_num) s.half_le
  obtain ⟨g1,g2,g3,g4⟩ := distances s.height_pos.le
  obtain ⟨hl,hτ,he⟩ := leg_bounds hm
  unfold Wide at p
  apply p.bound hd M (by positivity)
  apply (rank_price P f M _ _ _ (hub L)).trans
  rw [g4,g1,g2,Fintype.card_sum,Nat.cast_add,← two_mul,
    Real.logb_mul (by norm_num) hn.ne',Real.logb_mul (by positivity) ht.ne',
    Real.logb_div hn.ne' (by norm_num)]
  have h128 : Real.logb 2 128 = 7 := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.logb_pow]
    norm_num
  rw [h128, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_add (batchTriangle _) _ _,
    lane_price p W,g3]
  change perimeter L * (1 + Real.logb 2 (rows R)) + leg L * Real.logb 2 (rows W) +
    leg L * Real.logb 2 M.rank ≤ batchTriangle L * (Real.logb 2 (rows R)-7) +
      2*leg L * Real.logb 2 (rows W)
  linarith [s.triangle_le,mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ leg L)]

end ShiftNet.Width

#print axioms ShiftNet.Width.small_rank
