import Dilation

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
variable {S I : Type} [Fintype S] [DecidableEq S]
variable {A : Matrix S S K} {m p : ℕ}

variable (A : Matrix S S K) (E : Matrix S (R × W) K) (q : R × W → S)


def nodes (u : Fin p → K) (t : K) (a : Fin p) := 1 + t * u a

omit [Fintype R] [Fintype W] in
theorem expansion_curve (m : ℕ) (u : Fin p → K)
    (z : (R × W × Fin p) × ((R ⊕ R) × W × Fin p)) :
    ∃ f : Polynomial K, ∀ t : K,
      Polynomial.eval t f = matrixPoint (expand A E q m (nodes u t)) z := by
  obtain ⟨⟨i,w,a⟩,j,l,b⟩ := z
  cases j with
  | inl j =>
    exact ⟨Polynomial.C (delta K i j * delta K (w,a) (l,b)),fun _ => Polynomial.eval_C⟩
  | inr j =>
    refine ⟨(∑ k ∈ range m, (1 + Polynomial.X * Polynomial.C (u a))^k *
      Polynomial.C ((A^k * E) (q (i,w)) (j,l))) * Polynomial.C (delta K a b),?_⟩
    intro t
    simp [expand,matrixPoint,nodes,resolvent,Matrix.sum_mul,Matrix.smul_mul,
      Matrix.sum_apply,Polynomial.eval_finsetSum,mul_comm t]

omit [Fintype R] [Fintype W] in
theorem at_one [DecidableEq R] (h : A^m = 0) (Z : Matrix S (R × W) K)
    (hz : Z = E + A * Z) (H : Matrix R R K)
    (ht : ∀ i j, Z (q i) j = copies W H i j) (u : Fin p → K) :
    expand A E q m (nodes u 0) =
      copies (W × Fin p) (Matrix.fromCols (1 : Matrix R R K) H) := by
  ext ⟨i,w,a⟩ ⟨j,l,b⟩
  cases j with
  | inl j => by_cases e : i = j <;> simp [e,expand,copies,delta]
  | inr j =>
    have hh := exact_transfer h E Z hz
    by_cases e : w = l <;> simp [e,expand,nodes,hh,ht,copies,delta]

theorem border [Infinite K] [DecidableEq R] (h : A^m = 0)
    (Z : Matrix S (R × W) K) (hz : Z = E + A * Z) (H : Matrix R R K)
    (ht : ∀ i j, Z (q i) j = copies W H i j)
    (N : R → Finset R) (hl : localized A E q p N)
    (hr : rows S ≤ rows R * rows (W × Fin p) / 2^100)
    (hs : ∀ i, ((N i).card : ℝ) + 1 ≤ budget R) :
    matrixPoint (copies (W × Fin p) (Matrix.fromCols (1 : Matrix R R K) H)) ∈
      affineZariskiClosure (matrixPoint '' {M | Cheap M}) := by
  let u : Fin p → K := fun i => Infinite.natEmbedding K i.val
  choose F hF using expansion_curve A E q m u
  rw [← at_one A E q h Z hz H ht u, ← funext (fun z => hF z 0)]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t hne
  rw [funext (fun z => hF z t)]
  refine ⟨_,dilation A E q h (nodes u t) ?_ N hl hr hs,rfl⟩
  intro i j e
  exact Fin.ext ((Infinite.natEmbedding K).injective
    (mul_left_cancel₀ hne (add_left_cancel e)))

end ShiftNet.Width

#print axioms ShiftNet.Width.expansion_curve
#print axioms ShiftNet.Width.at_one
#print axioms ShiftNet.Width.border
