import Intervals
import Mathlib.Algebra.Field.Subfield.Basic


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


def rationals := (Rat.castHom ℝ).fieldRange

theorem rational_nat (n : ℕ) : (n:ℝ) ∈ rationals := by
  exact RingHom.mem_fieldRange.mpr ⟨n, by simp⟩

theorem rational_overlap {x a y b : ℝ} (hx : x ∈ rationals) (ha : a ∈ rationals)
    (hy : y ∈ rationals) (hb : b ∈ rationals) : overlap x a y b ∈ rationals := by
  have m {u v : ℝ} (p : u ∈ rationals) (q : v ∈ rationals) : min u v ∈ rationals := by
    rw [min_def]
    split <;> assumption
  exact rationals.sub_mem (rationals.sub_mem (m (rationals.add_mem hx ha)
    (rationals.add_mem hy hb)) (m (rationals.add_mem hx ha) hy))
    (rationals.sub_mem (m hx (rationals.add_mem hy hb)) (m hx hy))

theorem overlap_bound (x a y b : ℝ) (hb : 0 ≤ b) : overlap x a y b ≤ b := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

structure Margins (f : V → ℝ) (t : ℝ) : Prop where
  pos : ∀ i, 0 ≤ f i
  upper : ∀ i, f i ≤ 1
  gap : ∀ i, f i ≠ 0 → t ≤ f i
  rat : ∀ i, f i ∈ rationals

structure Sparse (T : V → V → ℝ) (t : ℝ) : Prop where
  rows : ∀ i, (univ.filter (fun j => 0 < T i j)).card * t ≤ 3
  cols : ∀ j, (univ.filter (fun i => 0 < T i j)).card * t ≤ 3

structure Coupling (T : V → V → ℝ) (f g : V → ℝ) (t : ℝ) : Prop extends Sparse T t where
  pos : ∀ i j, 0 ≤ T i j
  rat : ∀ i j, T i j ∈ rationals
  left : ∀ i, ∑ j, T i j = f i
  right : ∀ j, ∑ i, T i j = g j

variable {f g : V → ℝ} {t : ℝ}

section
variable [LinearOrder V]

theorem Margins.sparse (p : Margins f t) (y b : ℝ) (hb : 0 ≤ b) (bb : b ≤ 1) :
    (univ.filter (fun i => 0 < overlap (start univ f i) (f i) y b)).card * t ≤ 3 := by
  let S := univ.filter (fun i => 0 < overlap (start univ f i) (f i) y b)
  let l (i) := overlap (start univ f i) (f i) (y-1) (b+2)
  have q (i) (hi : i ∈ S) : t ≤ l i := by
    have h := (mem_filter.mp hi).2
    unfold l
    rw [overlap_widen (p.pos i) hb (p.upper i) h]
    apply p.gap
    intro e
    simp [overlap,e] at h
  have a := sum_le_sum q
  rw [sum_const,nsmul_eq_mul] at a
  refine a.trans ((sum_le_univ_sum_of_nonneg
    (f:=l) (fun i => overlap_nonneg (p.pos i) (by linarith))).trans ?_)
  unfold l
  rw [cover]
  exact (show overlap 0 (∑ i, f i) (y-1) (b+2) ≤ 3 from
    (overlap_bound _ _ _ _ (by linarith)).trans (by linarith)) |>.trans' (by simp [overlap])

theorem Margins.cover (p : Margins f t)
    (e : ∑ i, f i = ∑ j, g j) (i : V) :
    (∑ j, overlap (start univ g j) (g j) (start univ f i) (f i)) = f i := by
  have a : 0 ≤ start univ f i := sum_nonneg fun j _ => p.pos j
  have b := end_le f p.pos i
  rw [ShiftNet.Mixing.cover,← e,min_eq_right b,min_eq_right (show start univ f i ≤
    ∑ j, f j by linarith [p.pos i]),min_eq_left (add_nonneg a (p.pos i)),min_eq_left a]
  ring

end

/-- A bounded-degree coupling obtained by aligning consecutive intervals. -/
theorem coupling (p : Margins f t) (q : Margins g t) (e : ∑ i, f i = ∑ j, g j) :
    ∃ T, Coupling T f g t := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let T (i j : V) := overlap (start univ f i) (f i) (start univ g j) (g j)
  refine ⟨T,⟨⟨?_,?_⟩,fun i j => overlap_nonneg (p.pos i) (q.pos j),?_,?_,?_⟩⟩
  · intro i
    unfold T
    simp only [overlap_comm (start univ f i) (f i)]
    exact q.sparse _ _ (p.pos i) (p.upper i)
  · exact fun j => p.sparse _ _ (q.pos j) (q.upper j)
  · exact fun i j => rational_overlap (rationals.sum_mem fun a _ => p.rat a)
      (p.rat i) (rationals.sum_mem fun a _ => q.rat a) (q.rat j)
  · intro i
    unfold T
    simp only [overlap_comm (start univ f i) (f i)]
    exact p.cover e i
  exact q.cover e.symm

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.rational_nat
#print axioms ShiftNet.Mixing.rational_overlap
#print axioms ShiftNet.Mixing.overlap_bound
#print axioms ShiftNet.Mixing.Margins.sparse
#print axioms ShiftNet.Mixing.Margins.cover
#print axioms ShiftNet.Mixing.coupling
