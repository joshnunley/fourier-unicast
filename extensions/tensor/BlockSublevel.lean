import BlockTensor

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

theorem value_closure (φ : Point K) {S : Set (Matrix R (C × W) K)}
    {M : Matrix R (C × W) K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) {b : ℝ≥0}
    (cap : ∀ A ∈ S, value φ A ≤ b) : value φ M ≤ b := by
  let f (z : ∀ i, Legs R (C × W) C i) : MvPolynomial (R × (C × W)) K :=
    if (z 1 : C × W).1 = z 2 then MvPolynomial.X (z 0,z 1) else 0
  have he (A : Matrix R (C × W) K) :
      (fun z => MvPolynomial.eval (matrixPoint A) (f z)) = dataOf A := by
    have g (r : R) (j : C × W) (t : C) :
        MvPolynomial.eval (matrixPoint A) (if j.1 = t then MvPolynomial.X (r,j) else 0) =
          block A r j t := by
      unfold block
      split <;> simp [matrixPoint]
    exact funext fun z => g (z 0) (z 1) (z 2)
  apply coeffValue_le_of_mem_closure (A:=Legs R (C × W) C) φ (T:=dataOf M) (S:=dataOf '' S)
  · rw [← he M]
    apply mapsTo_affineZariskiClosure_of_polynomial f _ h
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨A,hA,(he A).symm⟩
  rintro _ ⟨A,hA,rfl⟩
  exact cap A hA

theorem mul_restricts (A : Matrix R D K) (U : Matrix D (C × W) K) :
    (tensor (A * U)).Restricts (tensor U) := by
  apply restrict_three A (delta K) (delta K)
  intro i j k
  by_cases h : j.1 = k
  · simp [block,delta,Matrix.mul_apply,mul_ite,h,mul_comm]
  simp [block,delta,mul_ite,ite_mul,h]

def Priced (P : SpectralPlacementPrices K Plane) (φ : Point K) (x a b : Plane) (d : ℝ) :=
  ∀ U : Raw.{0} (Fin 3) K, P.price U ![x,a,b] = d * Real.logb 2 (φ.val (ofRaw U) : ℝ)

variable {P : SpectralPlacementPrices K Plane} {φ : Point K} {x a b : Plane} {d : ℝ}

theorem Priced.lists (h : Priced P φ x a b d) : PricesListsAt P φ x a b d :=
  fun _ _ _ _ U => h (listRaw U)

theorem price_point (P : SpectralPlacementPrices K Plane) (x a b : Plane)
    (hd : 0 < d) (eq : P.price (Raw.diagonal (Fin 3) K (Fin 2)) ![x,a,b] = d) :
    ∃ φ : Point K, Priced P φ x a b d := by
  rcases placed_price_normalized_or_collapsed P ![x,a,b] with hc | ⟨ψ,t,_,he⟩
  · rw [hc] at eq
    exact (hd.ne eq).elim
  have h : d = t := by
    rw [← eq,he,rawLogPrice,ofRaw_diagonal_eq_natCast,
      show ψ.val (Fintype.card (Fin 2) : TensorClass (Fin 3) K) =
        Fintype.card (Fin 2) from map_natCast (normalizedSpectrum.toRingHom ψ) _]
    simp
  rw [h]
  exact ⟨ψ,he⟩

theorem Priced.bound (p : Priced P φ x a b d) (hd : 0 < d)
    (M : Matrix R (C × W) K) {t : ℝ} (ht : 0 < t)
    (m : P.price (tensor M) ![x,a,b] ≤ d * Real.logb 2 t) :
    (value φ M : ℝ) ≤ t := by
  rcases (value φ M).coe_nonneg.eq_or_lt with hz|hu
  · exact hz.symm.trans_le ht.le
  rw [p _] at m
  by_contra! hl
  exact (not_lt_of_ge (le_of_mul_le_mul_left m hd))
    ((Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) ht hu).mpr hl)

end ShiftNet.Width

#print axioms ShiftNet.Width.value_closure
#print axioms ShiftNet.Width.mul_restricts
#print axioms ShiftNet.Width.Priced.lists
#print axioms ShiftNet.Width.price_point
#print axioms ShiftNet.Width.Priced.bound
