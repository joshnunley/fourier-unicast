import Clear
import Mathlib.Data.Finset.Lattice.Fold

/-! Use one power for all requested outputs. The number of integer signals per old transmission is the coordinate count. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P J K : Type} [CommRing K] [Fintype J] {d : ℤ}
variable {N : Network V C} {m : Send V K C P}

theorem Coordinates.integer_code [Fintype V] (D : Coordinates K J d)
    (ok : AllPairs N m) :
    ∃ k : ℕ, Scaled N (D.clear N m) (d^k) := by
  choose t h using fun v w => (ok v w).index D
  let k := univ.sup fun v => univ.sup fun w => t v w
  refine ⟨k,fun v w => ?_⟩
  have ht : t v w ≤ k := by
    exact le_trans (Finset.le_sup (f := t v) (mem_univ w))
      (Finset.le_sup (f := fun v => univ.sup (t v)) (mem_univ v))
  refine (D.clear_signal ((h v w).raise ht) D.main).read ?_
  intro x
  simp [formula,D.cast,D.recover]

end ShiftNet

#print axioms ShiftNet.Coordinates.integer_code
