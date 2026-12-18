import Abelian

/-! Finite local expressions and their evaluation on a common tape of received messages. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet


abbrev Event (V C P : Type) := C × V × P

inductive Recipe (V C P : Type) where
  | input (w : V)
  | received (e : Event V C P)
  | mix (a b : ℤ) (left right : Recipe V C P)

variable {V C P A : Type} [AddCommGroup A] {N : Network V C} {m : Send V ℤ C P}

def entry (z : Send V A C P) (e : Event V C P) := z e.1 e.2.1 e.2.2

namespace Recipe

def value (z : Send V A C P) (v : V) : Recipe V C P → Signal V A
  | .input w => fun x => x v w
  | .received e => entry z e
  | .mix a b l r => fun x => a • l.value z v x + b • r.value z v x

def allowed (N : Network V C) (S : Event V C P → Prop) (v : V) : Recipe V C P → Prop
  | .input _ => True
  | .received e => N.link e.1 e.2.1 = v ∧ S e
  | .mix _ _ l r => l.allowed N S v ∧ r.allowed N S v

theorem mono {v : V} {S T : Event V C P → Prop} (r : Recipe V C P)
    (h : ∀ e, S e → T e) (hr : r.allowed N S v) : r.allowed N T v := by
  induction r with
  | input => trivial
  | received e => exact ⟨hr.1,h e hr.2⟩
  | mix _ _ _ _ ih jh => exact ⟨ih hr.1,jh hr.2⟩

variable [Fintype V]

theorem transfer (r : Recipe V C P) (v : V) :
    r.value (specialize A m) v = applyTo A (r.value m v) := by
  induction r with
  | input => exact (input_value ..).symm
  | received => rfl
  | mix a b l t ih jh =>
    simp only [value,ih,jh,zsmul_eq_mul,mix_value,Int.cast_id]

end Recipe

def Buildable (N : Network V C) (m : Send V ℤ C P) (S : Event V C P → Prop) (v : V)
    (s : Signal V ℤ) :=
  ∃ r : Recipe V C P, r.allowed N S v ∧ r.value m v = s

lemma Buildable.mono {v : V} {s : Signal V ℤ} {S T : Event V C P → Prop}
    (a : Buildable N m S v s) (h : ∀ e, S e → T e) : Buildable N m T v s := by
  obtain ⟨r,hr,eq⟩ := a
  exact ⟨r,r.mono h hr,eq⟩

def available (N : Network V C) (m : Send V ℤ C P) : ℕ → Event V C P → Prop
  | 0 => fun _ => False
  | t+1 => fun e => Buildable N m (available N m t) e.2.1 (entry m e)

theorem available_mono {t u : ℕ} (h : t ≤ u) (e : Event V C P) :
    available N m t e → available N m u e := by
  induction t generalizing u e with
  | zero => simp only [available,false_implies]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u => exact fun a => Buildable.mono a (ih (by omega : t ≤ u))

theorem Knows.time {v : V} {s : Signal V ℤ} (h : Knows N m v s) :
    ∃ t, Buildable N m (available N m t) v s := by
  induction h with
  | start v w => exact ⟨0,.input w,trivial,rfl⟩
  | mix a b _ _ ih jh =>
    obtain ⟨t,l,hl,el⟩ := ih
    obtain ⟨u,r,hr,er⟩ := jh
    refine ⟨max t u,.mix a b l r,⟨l.mono (available_mono (le_max_left _ _)) hl,
      r.mono (available_mono (le_max_right _ _)) hr⟩,?_⟩
    simp only [Recipe.value,el,er,zsmul_eq_mul,Int.cast_id]
  | pass c w p _ ih =>
    obtain ⟨t,ok⟩ := ih
    exact ⟨t+1,.received (c,w,p),⟨rfl,ok⟩,rfl⟩

end ShiftNet

#print axioms ShiftNet.Recipe
#print axioms ShiftNet.entry
#print axioms ShiftNet.Recipe.value
#print axioms ShiftNet.Recipe.allowed
#print axioms ShiftNet.Recipe.mono
#print axioms ShiftNet.Recipe.transfer
#print axioms ShiftNet.Buildable
#print axioms ShiftNet.Buildable.mono
#print axioms ShiftNet.available
#print axioms ShiftNet.available_mono
#print axioms ShiftNet.Knows.time
