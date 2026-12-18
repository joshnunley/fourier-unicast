import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A permutation sends one value around each fiber. Closure under one step reaches every vertex with the same label. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V T : Type}

open scoped Fin.NatCast in
lemma rotate_closed {n : ℕ} (P : Fin n → Prop) (step : ∀ x, P x → P (finRotate n x))
    (x y : Fin n) (h : P x) : P y := by
  let _ := x.neZero
  have all (k : ℕ) : P (x + (k : Fin n)) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      simpa only [finRotate_apply,Nat.cast_succ,add_assoc] using step _ ih
  simpa [add_sub_cancel] using all (y - x).val

def roundTrip (A : Type) [Fintype A] : Equiv.Perm A :=
  (Fintype.equivFin A).symm.permCongr (finRotate _)

lemma round_closed [Fintype V] (P : V → Prop)
    (step : ∀ x, P x → P (roundTrip V x)) (x y : V) (h : P x) : P y := by
  let e := Fintype.equivFin V
  have st (i : Fin (Fintype.card V)) (hi : P (e.symm i)) : P (e.symm (finRotate _ i)) := by
    simpa only [roundTrip,Equiv.permCongr_apply,Equiv.symm_symm,e,Equiv.apply_symm_apply]
      using step _ hi
  simpa using rotate_closed (fun i => P (e.symm i)) st (e x) (e y) (by simpa)

structure Rings (f : V → T) where
  next : Equiv.Perm V
  same : ∀ x, f (next x) = f x
  reach : ∀ P : V → Prop, (∀ x, P x → P (next x)) → ∀ x y, f x = f y → P x → P y

def rings [Fintype V] (f : V → T) : Rings f where
  next := (Equiv.sigmaFiberEquiv f).permCongr
    (Equiv.sigmaCongrRight fun t => roundTrip {v // f v = t})
  same x := (roundTrip {v // f v = f x} ⟨x,rfl⟩).property
  reach := by
    intro P step x y eq h
    let A := {v // f v = f y}
    have st (i : A) (hi : P i.val) : P (roundTrip A i).val := by
      have aux : (Equiv.sigmaFiberEquiv f).symm i.val = ⟨f y,i⟩ := by
        apply (Equiv.sigmaFiberEquiv f).injective
        rw [Equiv.apply_symm_apply]
        rfl
      have k := step i.val hi
      rw [Equiv.permCongr_apply,aux] at k
      exact k
    exact round_closed (fun v : A => P v.val) st ⟨x,eq⟩ ⟨y,rfl⟩ h

end ShiftNet

#print axioms ShiftNet.rotate_closed
#print axioms ShiftNet.roundTrip
#print axioms ShiftNet.round_closed
#print axioms ShiftNet.Rings
#print axioms ShiftNet.rings
