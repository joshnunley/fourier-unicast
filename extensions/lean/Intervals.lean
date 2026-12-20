import DemandMix
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


def overlap (x a y b : ℝ) :=
  min (x+a) (y+b) - min (x+a) y - (min x (y+b) - min x y)

theorem overlap_comm (x a y b : ℝ) : overlap x a y b = overlap y b x a := by
  unfold overlap
  rw [min_comm (x+a) (y+b),min_comm (x+a) y,min_comm x (y+b),min_comm x y]
  ring

theorem overlap_nonneg {x a y b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ overlap x a y b := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

theorem overlap_widen {x a y b : ℝ} (hz : 0 ≤ a) (hb : 0 ≤ b) (ha : a ≤ 1) (h : 0 < overlap x a y b) :
    overlap x a (y-1) (b+2) = a := by
  have h₁ : y < x+a := by
    by_contra! he
    unfold overlap at h
    simp only [min_def] at h
    split_ifs at h <;> linarith
  have h₂ : x < y+b := by
    by_contra! he
    unfold overlap at h
    simp only [min_def] at h
    split_ifs at h <;> linarith
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

section
variable [LinearOrder V]

def start (s : Finset V) (f : V → ℝ) (i : V) := ∑ j ∈ s with j < i, f j

omit [Fintype V] in
theorem telescope (s : Finset V) (f : V → ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ s, (g (start s f i + f i) - g (start s f i))) = g (∑ i ∈ s, f i) - g 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s lt ih =>
    have out : i ∉ s := fun h => (lt_irrefl i) (lt i h)
    have a : start (insert i s) f i = ∑ j ∈ s, f j := by
      simp only [start,filter_insert,lt_self_iff_false,if_false,filter_true_of_mem lt]
    have b (j : V) (hj : j ∈ s) : start (insert i s) f j = start s f j := by
      simp only [start,filter_insert,not_lt.mpr (lt j hj).le,if_false]
    rw [sum_insert out,sum_insert out,a,add_comm (f i)]
    have t := sum_congr (s₁:=s) (s₂:=s) rfl (fun j hj => congrArg
      (fun x => g (x+f j) - g x) (b j hj))
    rw [t,ih]
    ring

theorem end_le (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (i : V) :
    start univ f i + f i ≤ ∑ j, f j := by
  let s := univ.filter (· < i)
  have e : i ∉ s := by simp [s]
  rw [add_comm,show start univ f i = ∑ j ∈ s, f j from rfl,← sum_insert e]
  exact sum_le_univ_sum_of_nonneg hf

theorem cover (f : V → ℝ) (y b : ℝ) :
    (∑ i, overlap (start univ f i) (f i) y b) =
      min (∑ i, f i) (y+b) - min (∑ i, f i) y - (min 0 (y+b) - min 0 y) :=
  telescope univ f (fun x => min x (y+b) - min x y)

end

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.overlap_comm
#print axioms ShiftNet.Mixing.overlap_nonneg
#print axioms ShiftNet.Mixing.overlap_widen
#print axioms ShiftNet.Mixing.telescope
#print axioms ShiftNet.Mixing.end_le
#print axioms ShiftNet.Mixing.cover
