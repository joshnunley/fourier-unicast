import Assembly
import Redistribute


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


def rescale (X : V → V → ℝ) (μ : ℝ) (i j : V) := X i j / μ

def parts (T P : V → V → ℝ) (f : V → ℝ) (μ : ℝ) (u i j : V) :=
  (T u i * (P i j / f i)) / μ

variable {T P : V → V → ℝ} {f g : V → ℝ} {μ t c : ℝ}

theorem split_direct (p : Traffic P f g) (a : Coupling T (fun _ => μ) f t) :
    Split (rescale T μ) (rescale P μ) (rescale (distribute T P f) μ)
      (Equiv.refl V) (parts T P f μ) := by
  refine ⟨?_,?_,?_,Or.inl rfl⟩
  · intro u i
    simp only [parts,rescale,div_eq_mul_inv,← sum_mul,← mul_sum,p.rows]
    by_cases h : f i = 0
    · rw [le_antisymm ((a.point u i).trans_eq h) (a.pos u i),zero_mul]
    rw [mul_inv_cancel₀ h,mul_one]
  · intro i j
    simp only [parts,rescale,div_eq_mul_inv,← sum_mul,a.right,Equiv.refl_apply]
    by_cases h : f i = 0
    · rw [h,zero_mul,le_antisymm ((p.point i j).trans_eq h) (p.pos i j),zero_mul]
    rw [← div_eq_mul_inv (P i j) (f i),mul_div_cancel₀ _ h]
  intro i j
  simp only [parts,rescale,distribute,div_eq_mul_inv,← sum_mul]

theorem parts_weight (p : Traffic P f g) (a : Coupling T (fun _ => μ) f t)
    (m : Margins f t) (h : Weight μ) (u i j : V) : Weight (parts T P f μ u i j) :=
  Weight.div (Weight.mul ⟨a.pos u i,a.rat u i⟩ (Weight.div ⟨p.pos i j,p.rat i j⟩
    ⟨m.pos i,m.rat i⟩)) h

variable {A : Type} [Fintype A] {σ : A → Equiv.Perm V}

theorem Coupling.build (a : Coupling T (fun _ => μ) f t) (hm : 0 < μ) (r : μ ∈ rationals) :
    Build σ t c 1 (rescale T μ) := by
  apply Build.direct
  · refine ⟨?_,?_⟩
    · intro i
      simpa only [rescale,div_pos_iff_of_pos_right hm] using a.rows i
    intro j
    simpa only [rescale,div_pos_iff_of_pos_right hm] using a.cols j
  · simp only [rescale,div_eq_mul_inv,← sum_mul,a.left,sum_const,card_univ,
      nsmul_eq_mul,mul_inv_cancel₀ hm.ne',mul_one,le_refl]
  exact fun i j => Weight.div ⟨a.pos i j,a.rat i j⟩ ⟨hm.le,r⟩

theorem Coupling.build_reverse (a : Coupling T (fun _ => μ) f t) (hm : 0 < μ)
    (r : μ ∈ rationals) : Build σ t c 1 (turn (rescale T μ)) := by
  apply Build.direct
  · refine ⟨?_,?_⟩
    · intro i
      simpa only [turn,rescale,div_pos_iff_of_pos_right hm] using a.cols i
    intro j
    simpa only [turn,rescale,div_pos_iff_of_pos_right hm] using a.rows j
  · rw [sum_comm]
    simp only [turn,rescale,div_eq_mul_inv,← sum_mul,a.left,sum_const,card_univ,
      nsmul_eq_mul,mul_inv_cancel₀ hm.ne',mul_one,le_refl]
  exact fun i j => Weight.div ⟨a.pos j i,a.rat j i⟩ ⟨hm.le,r⟩

theorem Build.balanced {U : V → V → ℝ}
    (p : Traffic P f g) (a : Margins f t) (b : Margins g t)
    (s : Coupling T (fun _ => μ) f t) (v : Coupling U (fun _ => μ) g t)
    (hm : 0 < μ) (r : μ ∈ rationals)
    (l : Build σ t c 1 (rescale P μ)) : Build σ t c 5 (productDemand P T U f g μ) := by
  have x : Weight μ := ⟨hm.le,r⟩
  have y := (s.build hm r).splice l (split_direct p s) (parts_weight p s a x)
  have z := (p.transfer a s).turn
  exact y.splice (v.build_reverse hm r) (split_direct z v).reverse
    (fun j k i => parts_weight z v b x i k j)

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.split_direct
#print axioms ShiftNet.Mixing.parts_weight
#print axioms ShiftNet.Mixing.Coupling.build
#print axioms ShiftNet.Mixing.Coupling.build_reverse
#print axioms ShiftNet.Mixing.Build.balanced
