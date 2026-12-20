import Specialize
import Counting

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

open ShiftNet.Mixing
variable {V : Type} {G : Links V} {d : ℝ}


/-- Inclusive neighborhoods, with the radius zero ball reduced to the center. -/
def around (G : Links V) (v : V) := insert v (G v)

def reach (G : Links V) : ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => (around G v).biUnion (reach G n)

theorem reach_size (g : Bound G d) (hd : 0 ≤ d) (v : V) (n : ℕ) :
    ((reach G n v).card : ℝ) ≤ (d+1)^n := by
  induction n generalizing v with
  | zero => simp [reach]
  | succ n ih =>
    have h : ((around G v).card : ℝ) ≤ d+1 := by
      simp only [around,card_insert_of_notMem (g.simple v),Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (g.degree v) _
    rw [reach]
    refine le_trans (b:=∑ w ∈ around G v, ((reach G n w).card : ℝ)) ?_ ?_
    · exact_mod_cast card_biUnion_le
    apply le_trans (sum_le_sum (s:=around G v) (fun i _ => ih i))
    rw [sum_const,nsmul_eq_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem reach_mono (v : V) {i j : ℕ} (h : i ≤ j) : reach G i v ⊆ reach G j v := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro u hu
    rw [reach]
    exact mem_biUnion.mpr ⟨v,mem_insert_self _ _,ih hu⟩

theorem timed_zero (A : Matrix S S K) (time : S → ℕ)
    (ha : ∀ s t, A s t ≠ 0 → time t < time s) :
    ∃ m : ℕ, A^m = 0 := by
  have f (i : ℕ) (s t : S) (hn : (A^i) s t ≠ 0) : i ≤ time s := by
    induction i generalizing s with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [pow_succ',Matrix.mul_apply] at hn
      obtain ⟨u,_,he⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u (right_ne_zero_of_mul he))
        (ha _ _ (left_ne_zero_of_mul he)))
  refine ⟨univ.sup time + 1,?_⟩
  ext s t
  by_contra hn
  exact (Nat.not_succ_le_self _) ((f _ s t hn).trans (le_sup (f:=time) (mem_univ s)))

end ShiftNet.Width

#print axioms ShiftNet.Width.reach_size
#print axioms ShiftNet.Width.reach_mono
#print axioms ShiftNet.Width.timed_zero
