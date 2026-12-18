import Cycles
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! A finite list of channels, each a permutation. Each indexed scalar may be sent once. Receivers can only use previously derived information. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V K : Type} [CommRing K]

abbrev Signal (V K : Type) := (V → V → K) → K

structure Network (V C : Type) where
  link : C → Equiv.Perm V

variable {C P : Type}

abbrev Send (V K C P : Type) := C → V → P → Signal V K

/-- A derivation is a finite tree. Both arguments of a local operation have
already been learned. The same applies to a transmission at its tail. -/
inductive Knows (N : Network V C) (m : Send V K C P) : V → Signal V K → Prop where
  | start (v w : V) : Knows N m v fun x => x v w
  | mix {v : V} {s t : Signal V K} (a b : K) (hs : Knows N m v s) (ht : Knows N m v t) :
      Knows N m v fun x => a * s x + b * t x
  | pass (c : C) (v : V) (p : P) (h : Knows N m v (m c v p)) :
      Knows N m (N.link c v) (m c v p)

def AllPairs (N : Network V C) (m : Send V K C P) :=
  ∀ v w, Knows N m w (fun x => x v w)

lemma Knows.zero {N : Network V C} {m : Send V K C P} (v : V) :
    Knows N m v (fun _ => 0) := by
  have a := Knows.start (N := N) (m := m) v v
  simpa using mix 0 0 a a

/-- A single tape entry suffices for repeated uses at the same receiver. -/
lemma Knows.spread {N : Network V C} {m : Send V K C P} {T : Type}
    {f : V → T} (r : Rings f) (c : C) (p : P) (link : N.link c = r.next)
    (a b : V) (h : f a = f b) (s : Signal V K)
    (const : ∀ v, f v = f a → m c v p = s) (hs : Knows N m a s) :
    Knows N m b s := by
  have step (v : V) (hv : f v = f a ∧ Knows N m v s) :
      f (r.next v) = f a ∧ Knows N m (r.next v) s := by
    refine ⟨(r.same v).trans hv.1,?_⟩
    have eq := const v hv.1
    have g := pass (N := N) (m := m) c v p (by rw [eq]; exact hv.2)
    rw [link,eq] at g
    exact g
  exact (r.reach (fun v => f v = f a ∧ Knows N m v s) step a b h ⟨rfl,hs⟩).2

end ShiftNet

#print axioms ShiftNet.Network
#print axioms ShiftNet.Knows
#print axioms ShiftNet.AllPairs
#print axioms ShiftNet.Knows.zero
#print axioms ShiftNet.Knows.spread
