import Interpolation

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


def expand (m : ℕ) (v : Fin p → K) :
    Matrix (R × W × Fin p) ((R ⊕ R) × W × Fin p) K :=
  Matrix.of fun i j => match j.1 with
    | .inl u => delta K i.1 u * delta K i.2 j.2
    | .inr u => (resolvent A m (v i.2.2) * E) (q (i.1,i.2.1)) (u,j.2.1) *
        delta K i.2.2 j.2.2

def localized (p : ℕ) (N : R → Finset R) :=
  ∀ (i j : R) (_ : j ∉ N i) (u w : W) (k : ℕ), k < p →
    (A^k * E) (q (i,u)) (j,w) = 0

def withSelf (N : R → Finset R) (i : R) : Finset (R ⊕ R) :=
  insert (Sum.inl i) ((N i).image Sum.inr)

theorem dilation (h : A^m = 0) (v : Fin p → K) (hv : Function.Injective v)
    (N : R → Finset R) (hz : localized A E q p N)
    (hr : rows S ≤ rows R * rows (W × Fin p) / 2^100)
    (hs : ∀ i, ((N i).card : ℝ) + 1 ≤ budget R) : Cheap (expand A E q m v) := by
  let X : Matrix (R × W × Fin p) S K :=
    Matrix.of fun i t => leftFactor A m v (q (i.1,i.2.1),i.2.2) t
  let Y : Matrix S ((R ⊕ R) × W × Fin p) K :=
    Matrix.of fun t j => Sum.elim (fun _ => 0)
      (fun u => rightFactor A E v t ((u,j.2.1),j.2.2)) j.1
  refine ⟨X * Y, expand A E q m v - X * Y, (add_sub_cancel _ _).symm, ?_, withSelf N, ?_,?_⟩
  · apply le_trans _ hr
    exact_mod_cast (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  · rintro i ⟨w,a⟩ ⟨j,u,b⟩ hj
    cases j with
    | inl j =>
      have hij : i ≠ j := by simpa [withSelf,eq_comm] using hj
      simp [expand,delta,hij,Y,Matrix.mul_apply]
    | inr j =>
      have hji : j ∉ N i := by simpa [withSelf] using hj
      apply sub_eq_zero.mpr
      exact (interpolation h E v hv (hz i j hji w u) a b).symm
  intro i
  simpa [withSelf,card_image_of_injective _ Sum.inr_injective] using hs i

end ShiftNet.Width

#print axioms ShiftNet.Width.dilation
