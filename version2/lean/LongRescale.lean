import LongFlow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long

variable {I X : Type} [Fintype I] [Fintype X] {G : X → X → Prop} {s t : I → X}

/-- A fractional routing of R symbols per request on unit-capacity links.
Both orientations draw on the same budget. -/
structure Routing (G : X → X → Prop) (s t : I → X) (R : ℝ) where
  flow : I → X → X → ℝ
  positive : ∀ a i j, 0 ≤ flow a i j
  support : ∀ a i j, ¬G i j → flow a i j = 0
  budget : ∀ i j, (∑ a, (flow a i j + flow a j i)) ≤ 1
  balance : ∀ a i,
    (∑ j, flow a j i) - (∑ j, flow a i j) =
      (if i = t a then R else 0) - (if i = s a then R else 0)

def Routing.normalize {R : ℝ} (f : Routing G s t R) (h : 0 < R) : Flow G s t (1/R) where
  nonnegative := by positivity
  flow a i j := f.flow a i j / R
  positive a i j := div_nonneg (f.positive a i j) h.le
  support a i j e := by rw [f.support a i j e,zero_div]
  budget i j := by
    simp only [← add_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (f.budget i j) h.le
  balance a i := by
    simp only [← Finset.sum_div, ← sub_div, f.balance]
    split_ifs <;> simp [h.ne']

theorem throughput {q : ℕ} {b C : ℝ} {n : ℕ} (hq : 0 < q)
    (bound : ∀ c : ℝ, Flow G s t c → q * b ≤ C*n*c)
    {R : ℝ} (pos : 0 < R) (f : Routing G s t R) :
    b * R ≤ C * ((n:ℝ)/q) := by
  have z := bound (1/R) (f.normalize pos)
  rw [← mul_div_assoc, mul_one] at z
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr
  calc
    _ = q * b * R := by ring
    _ ≤ C*n := (le_div_iff₀ pos).mp z

end ShiftNet.Long

#print axioms ShiftNet.Long.Routing.normalize
#print axioms ShiftNet.Long.throughput
