import Protocol
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

/-! Each operation has finitely many rational coordinates. Powers of d clear every multiplication matrix. Signals on an edge will use a single common scaling. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P J K : Type} [CommRing K] [Fintype J] {d : ℤ}

structure Coordinates (K J : Type) [CommRing K] [Fintype J] (d : ℤ) where
  eval : J → K → ℚ
  add : ∀ j x y, eval j (x + y) = eval j x + eval j y
  unit : J → ℤ
  main : J
  recover : unit main = 1
  cast : ∀ j (x : ℤ), eval j ↑x = (unit j:ℚ) * x
  multiply : ∀ a : K, ∃ e : ℕ, ∃ M : J → J → ℤ, ∀ j x,
    (d:ℚ)^e * eval j (a * x) = ∑ i, (M j i : ℚ) * eval i x

variable {N : Network V C} {m : Send V K C P}

def Scaled (N : Network V C) (m : Send V K C P) (s : K) :=
  ∀ v w, Knows N m w (fun x => s * x v w)

inductive Indexed (D : Coordinates K J d) (N : Network V C) (m : Send V K C P) :
    ℕ → V → Signal V K → Prop where
  | start (v w : V) : Indexed D N m 0 v (fun x => x v w)
  | up {k : ℕ} {v : V} {s : Signal V K} (h : Indexed D N m k v s) :
      Indexed D N m (k+1) v s
  | plus {k : ℕ} {v : V} {s t : Signal V K} (hs : Indexed D N m k v s)
      (ht : Indexed D N m k v t) : Indexed D N m (k+1) v (fun x => s x + t x)
  | times {k : ℕ} {v : V} {s : Signal V K} (a : K) (e : ℕ) (M : J → J → ℤ)
      (eq : ∀ j x, (d:ℚ)^e * D.eval j (a * x) = ∑ i, (M j i:ℚ) * D.eval i x)
      (h : Indexed D N m k v s) :
      Indexed D N m (k+e+1) v (fun x => a * s x)
  | pass {k : ℕ} (c : C) (v : V) (p : P) (h : Indexed D N m k v (m c v p)) :
      Indexed D N m (k+1) (N.link c v) (m c v p)

variable {D : Coordinates K J d}

lemma Indexed.raise {k l : ℕ} {v : V} {s : Signal V K}
    (h : Indexed D N m k v s) (hl : k ≤ l) : Indexed D N m l v s := by
  induction hl with
  | refl => exact h
  | step _ ih => exact .up ih

lemma Knows.index (D : Coordinates K J d) {v : V} {s : Signal V K} (h : Knows N m v s) :
    ∃ k, Indexed D N m k v s := by
  induction h with
  | start v w => exact ⟨_,.start v w⟩
  | pass c v p _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨_,.pass c v p hk⟩
  | mix a b _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    obtain ⟨u,A,ha⟩ := D.multiply a
    obtain ⟨v,B,hb⟩ := D.multiply b
    exact ⟨max (i+u+1) (j+v+1) + 1,.plus
      ((Indexed.times a u A ha hi).raise (le_max_left _ _))
      ((Indexed.times b v B hb hj).raise (le_max_right _ _))⟩

end ShiftNet

#print axioms ShiftNet.Coordinates
#print axioms ShiftNet.Scaled
#print axioms ShiftNet.Indexed
#print axioms ShiftNet.Indexed.raise
#print axioms ShiftNet.Knows.index
