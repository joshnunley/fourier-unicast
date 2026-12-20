import RankPrice
import TensorInput4

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

def hub (L : ℝ) : Plane := WithLp.toLp 2 ![-1/4,L/4]
def leg (L : ℝ) := Real.sqrt (L^2+1)/4
def perimeter (L : ℝ) := (leg L + Real.sqrt (9*L^2+1)/4 + L)/2

private theorem plane_dist (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a,b] : Plane) (WithLp.toLp 2 ![c,d]) =
      Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

theorem distances {L : ℝ} (hL : 0 ≤ L) :
    dist batchCenter (hub L) = leg L ∧
    dist (hub L) (rectangleSites L 1 0) = leg L ∧
    dist batchCenter (rectangleSites L 1 0) = 2 * leg L ∧
    (dist (hub L) (rectangleSites L 1 0) + dist (hub L) (rectangleSites L 1 2) +
      dist (rectangleSites L 1 0) (rectangleSites L 1 2))/2 = perimeter L := by
  have h (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x/16) = Real.sqrt x/4 := by
    rw [Real.sqrt_div hx]
    norm_num
  have u : dist (hub L) (rectangleSites L 1 0) = leg L := by
    rw [leg,← h _ (by positivity)]
    exact (plane_dist (-1/4) (L/4) (-1/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  have v : dist (hub L) (rectangleSites L 1 2) = Real.sqrt (9*L^2+1)/4 := by
    rw [← h _ (by positivity)]
    exact (plane_dist (-1/4) (L/4) (-1/2) (-L/2)).trans (congrArg Real.sqrt (by ring))
  refine ⟨?_,u,?_,?_⟩
  · rw [leg,← h _ (by positivity)]
    exact (plane_dist 0 0 (-1/4) (L/4)).trans (congrArg Real.sqrt (by ring))
  · rw [batch_center_dist,leg]
    ring
  rw [u,v,(batch_vertical hL).1,perimeter]

theorem leg_bounds {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    let L := batchHeight m
    1/4 ≤ leg L ∧ perimeter L ≤ 1 ∧ (perimeter L + leg L - batchTriangle L)*m ≤ 11 := by
  let L := batchHeight m
  let v := Real.sqrt (9*L^2+1)
  let u := Real.sqrt (L^2+1)
  have hs : 0 < Real.sqrt m := by linarith
  have hp := Real.sqrt_pos.mp hs
  have he : L^2*m = 256/25 := by
    unfold L batchHeight
    rw [div_pow, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
    norm_num
  have lu : u^2 = L^2+1 := Real.sq_sqrt (by positivity)
  have lv : v^2 = 9*L^2+1 := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have h2 : v ≤ 1 + 9*L^2/2 := by nlinarith [sq_nonneg (L^2)]
  have hL : L ≤ 1/100 := (batch_scale_bounds hm).height_le
  have hL' : 0 < L := (batch_scale_bounds hm).height_pos
  have hh : u ≤ 2 := by nlinarith
  change 1/4 ≤ u/4 ∧ (u/4+v/4+L)/2 ≤ 1 ∧ ((u/4+v/4+L)/2+u/4-(L+u)/2)*m ≤ 11
  refine ⟨by linarith, by nlinarith, ?_⟩
  have h : (u/4+v/4+L)/2+u/4-(L+u)/2 ≤ L^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h hp.le]

end ShiftNet.Width

#print axioms ShiftNet.Width.distances
#print axioms ShiftNet.Width.leg_bounds
