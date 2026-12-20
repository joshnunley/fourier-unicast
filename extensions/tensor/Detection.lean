import Barrier

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

def PlaneInput (K : Type) [Field K] : Prop :=
  ∃ P : SpectralPlacementPrices K Plane, Flat P ∧
    (∀ L : ℝ, 0 < L →
      P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites L 1) = L+1) ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Admissible G K →
      ∀ (e : G ≃ Character G K) (L : ℝ), 0 < L →
      rectanglePrice (fourierPhasePrice P) ((fourierMatrix G K).submatrix e id) L 1 =
        (L + Real.sqrt (L^2 + 1^2)) * Real.logb 2 (Fintype.card G)

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem gram (h : Admissible G K) (e : G ≃ Character G K)
    (i j : G) (hne : j ≠ -i) :
    let H := (fourierMatrix G K).submatrix e id
    (Hᵀ * H) i j = 0 := by
  change (∑ k, fourierMatrix G K (e k) i * fourierMatrix G K (e k) j) = 0
  rw [e.sum_comp (fun t => fourierMatrix G K t i * fourierMatrix G K t j)]
  exact (fourier_gram_entry G h i j).trans (if_neg (Ne.symm hne))

theorem detects (hp : PlaneInput K) (had : Admissible G K) (hm : large G) :
    ∃ H : Matrix G G K, ∀ (W : Type) [Fintype W] [Nonempty W],
      matrixPoint (copies W (Matrix.fromCols (1 : Matrix G G K) H)) ∉
        affineZariskiClosure (matrixPoint '' {M | Cheap M}) := by
  obtain ⟨P,f,norm,sat⟩ := hp
  let L := height G
  let d := batchTriangle L
  have S := batch_scale_bounds hm
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) S.half_le
  obtain ⟨φ,hl⟩ := price_point P batchCenter (rectangleSites L 1 0)
    (rectangleSites L 1 2) hd (by
      rw [triangle_label_price P f,batch_center_dist,batch_center_dist,(batch_vertical S.height_pos.le).1]
      simp [d,batchTriangle]
      ring)
  obtain ⟨_,χ,_,hr⟩ := exists_batch_triangle_points P f S.height_pos
  obtain ⟨ψ,hψ⟩ := exists_batch_rectangle_point P S.height_pos (norm _ S.height_pos)
  obtain ⟨self,hs⟩ := exists_symmetric_character_equiv G K had
  let e := Multiplicative.ofAdd.trans self.toEquiv
  let H := (fourierMatrix G K).submatrix e id
  have hsymm : Hᵀ = H := by
    ext i j
    exact congrArg Units.val (hs j i)
  have hprice : phasePointValue ψ H = (2:ℝ) ^ (2*d * Real.logb 2 (Fintype.card G) / (L+1)) := by
    have hh := sat G had e L S.height_pos
    change fourierPhasePrice P H (rectangleSites L 1) = _ at hh
    rw [hψ] at hh
    have hnz : H ≠ 0 := by
      intro hz
      have h := congrFun (congrFun hz (e.symm 1)) 0
      simp [H,fourierMatrix] at h
    have hpos : 0 < phasePointValue ψ H := by
      exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue ψ _ (phaseRaw_coeff_ne_zero.mpr hnz))
    have heq : 2*d * Real.logb 2 (Fintype.card G) / (L+1) = Real.logb 2 (phasePointValue ψ H) := by
      apply (div_eq_iff (by linarith [S.height_pos] : L+1 ≠ 0)).mpr
      unfold d batchTriangle
      rw [mul_comm (Real.logb 2 (phasePointValue ψ H)), hh]
      ring_nf
    rw [heq, Real.rpow_logb (by norm_num) (by norm_num) hpos]
  have hfull := full_list_detection P φ χ ψ hl.lists hr hψ hd (by linarith [S.height_pos])
    S.ratio S.gap H hsymm (fun i => -i) (gram had e) hprice
  exact ⟨H,fun W _ _ => barrier f hl hm W H hfull⟩

end ShiftNet.Width

#print axioms ShiftNet.Width.gram
#print axioms ShiftNet.Width.detects
