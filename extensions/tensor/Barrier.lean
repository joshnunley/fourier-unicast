import SmallRank

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

variable {P : SpectralPlacementPrices K Plane} {φ : Point K} {x a b : Plane} {d : ℝ}

def budget (R : Type) [Fintype R] := (2:ℝ) ^ (Real.sqrt (Real.logb 2 (rows R)) / 8)

def Cheap (M : Matrix (R × W) ((R ⊕ R) × W) K) : Prop :=
  ∃ A B, M = A + B ∧ ((A : Matrix (R × W) ((R ⊕ R) × W) K).rank : ℝ) ≤
    rows R * rows W / 2^100 ∧ ∃ s : R → Finset (R ⊕ R),
    (∀ z u j, j.1 ∉ s z → B (z,u) j = 0) ∧ ∀ z, ((s z).card : ℝ) ≤ budget R

variable [Nonempty W] [Nonempty R]

theorem cheap_bound (f : Flat P) (p : Wide P φ R) (hm : large R)
    (M : Matrix (R × W) ((R ⊕ R) × W) K) (h : Cheap M) :
    (value φ M : ℝ) ≤ 9/5 * rows R * lane φ W := by
  obtain ⟨A,B,rfl,hr,s,hs,hb⟩ := h
  have ha := small_rank f p hm A hr
  have hp := batch_scale_bounds hm
  have hl := lane_pos φ W
  have hn : 0 < rows R := by unfold rows; positivity
  have hd : 0 < batchTriangle (height R) := lt_of_lt_of_le (by norm_num) hp.half_le
  unfold Wide at p
  have hu := sparse_price p f hd B s hs hb
  rw [(batch_vertical hp.height_pos.le).1] at hu
  have hv : (value φ B : ℝ) ≤ rows R * (179/100 * lane φ W) := hu.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (batch_dictionary_exponent hm)
      hl.le) hn.le)
  apply (NNReal.coe_le_coe.mpr (value_add φ A B)).trans
  rw [NNReal.coe_add]
  linarith [mul_pos hn hl]

theorem barrier [DecidableEq R] (f : Flat P) (p : Wide P φ R) (hm : large R)
    (W : Type) [Fintype W] [Nonempty W] (H : Matrix R R K)
    (hfull : 181/100 * rows R ≤ (listValue φ (Matrix.fromCols (1 : Matrix R R K) H) : ℝ)) :
    matrixPoint (copies W (Matrix.fromCols (1 : Matrix R R K) H)) ∉
      affineZariskiClosure (matrixPoint '' {M | Cheap M}) := by
  intro h
  have hn : 0 < rows R := by unfold rows; positivity
  have hl := lane_pos φ W
  have hq := value_closure φ h (b:=⟨9/5 * rows R * lane φ W, by positivity⟩)
    (fun M hm' => NNReal.coe_le_coe.mp (cheap_bound f p hm M hm'))
  rw [copies_value] at hq
  have hle := NNReal.coe_le_coe.mpr hq
  rw [NNReal.coe_mul] at hle
  have hn' : (listValue φ (Matrix.fromCols (1 : Matrix R R K) H) : ℝ) ≤ 9/5 * rows R := le_of_mul_le_mul_right hle hl
  linarith

end ShiftNet.Width

#print axioms ShiftNet.Width.cheap_bound
#print axioms ShiftNet.Width.barrier
