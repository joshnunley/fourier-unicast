import Enlarge
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.NatInt

/-! An integer certificate specializes to any abelian group by evaluation on single-entry input arrays. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P A : Type} [AddCommGroup A] {N : Network V C}

inductive Learns (N : Network V C) (m : Send V A C P) : V → Signal V A → Prop where
  | start (v w : V) : Learns N m v fun x => x v w
  | mix {v : V} {s t : Signal V A} (a b : ℤ) (hs : Learns N m v s) (ht : Learns N m v t) :
      Learns N m v fun x => a • s x + b • t x
  | pass (c : C) (v : V) (p : P) (h : Learns N m v (m c v p)) :
      Learns N m (N.link c v) (m c v p)

variable [Fintype V]

def single (i j a b : V) : ℤ := if i = a then (if j = b then 1 else 0) else 0

def applyTo (A : Type) [AddCommGroup A] (s : Signal V ℤ) : Signal V A :=
  fun x => ∑ i, ∑ j, s (single i j) • x i j

def specialize (A : Type) [AddCommGroup A] (a : Send V ℤ C P) : Send V A C P :=
  fun c v p => applyTo A (a c v p)

lemma input_value (v w : V) : applyTo A (fun x => x v w) = (fun x => x v w) := by
  ext x
  simp [applyTo,single,ite_smul]

lemma mix_value (b c : ℤ) (s t : Signal V ℤ) :
    applyTo A (fun x => b * s x + c * t x) =
    (fun x => b • applyTo A s x + c • applyTo A t x) := by
  ext x
  simp only [applyTo,add_smul,mul_smul,smul_sum,sum_add_distrib]

lemma Knows.specialize {m : Send V ℤ C P} {v : V} {s : Signal V ℤ} (h : Knows N m v s) :
    Learns N (ShiftNet.specialize A m) v (applyTo A s) := by
  induction h with
  | start v w => rw [input_value]; exact .start v w
  | mix a b _ _ ih jh => rw [mix_value]; exact .mix a b ih jh
  | pass c v p _ ih => exact Learns.pass c v p ih

theorem abelian {m : Send V ℤ C P} (ok : AllPairs N m) (v w : V) :
    Learns N (specialize A m) w (fun x => x v w) := by
  simpa only [input_value] using (ok v w).specialize (A := A)

end ShiftNet

#print axioms ShiftNet.Learns
#print axioms ShiftNet.single
#print axioms ShiftNet.applyTo
#print axioms ShiftNet.specialize
#print axioms ShiftNet.input_value
#print axioms ShiftNet.mix_value
#print axioms ShiftNet.Knows.specialize
#print axioms ShiftNet.abelian
