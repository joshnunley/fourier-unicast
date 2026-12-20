import GroupFloor

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open ShiftNet.Mixing
variable {V I A B : Type} [AddCommGroup A] {k p : ℕ}
variable {G : Links V} {s t : I → V} {c : ℝ}

variable [Fintype I]

omit [Fintype I] in
theorem span_events {s : I → V} {E : Type} [Fintype E] (T : Tape V I K E)
    {v : V} {f : Message I K} (h : Mixing.Local s T.after v f)
    (dis : ∀ j, s j ≠ v) :
    ∃ a : E → K, ∀ x, f x = ∑ e, a e * T.value e x := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | source j he => exact (dis j he).elim
  | received u =>
    obtain ⟨e,_,_,rfl⟩ := u
    exact ⟨delta K e,by intro x; simp [delta,ite_mul]⟩
  | mix a b _ _ l r =>
    obtain ⟨u,hu⟩ := l
    obtain ⟨w,hw⟩ := r
    exact ⟨fun e => a*u e+b*w e,by intro x; simp only [hu,hw,mul_sum,add_mul,
      sum_add_distrib,mul_assoc]⟩

theorem cut (P : Program K G s t c) (dis : ∀ i j, s j ≠ t i) : rows I ≤ c := by
  choose a ha using fun i => span_events P.tape (P.decode i) (dis i)
  let M : Matrix P.E I K := Matrix.of fun e j => P.tape.value e (fun i => delta K i j)
  let X := Matrix.of a
  have h : X * M = 1 := by
    ext i j
    rw [Matrix.one_apply,Matrix.mul_apply]
    simpa only [X,M,Matrix.of_apply,readAt,delta] using
      (ha i (fun i => delta K i j)).symm
  have z := (Matrix.rank_mul_le_left X M).trans (Matrix.rank_le_card_width X)
  rw [h,Matrix.rank_one] at z
  exact le_trans (by exact_mod_cast z) P.cost

end ShiftNet.Width

#print axioms ShiftNet.Width.span_events
#print axioms ShiftNet.Width.cut
