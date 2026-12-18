import Enlarge
import Mathlib.RingTheory.Coprime.Lemmas

/-! Run two scaled codes on the same vertices and apply Bézout's identity at the receivers. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C D P Q K : Type} [CommRing K]
  {N : Network V C} {M : Network V D}
  {a : Send V K C P} {b : Send V K D Q}

lemma Knows.includeTape (i : C → D) (j : P → Q)
    (links : ∀ c, M.link (i c) = N.link c)
    (tapes : ∀ c v p, b (i c) v (j p) = a c v p)
    {v : V} {s : Signal V K} (h : Knows N a v s) : Knows M b v s := by
  induction h with
  | start v w => exact .start v w
  | mix x y _ _ ih jh => exact .mix x y ih jh
  | pass c v p _ ih =>
    have h' := Knows.pass (N := M) (m := b) (i c) v (j p) (by rw [tapes]; exact ih)
    rw [links,tapes] at h'
    exact h'

def overlay (N : Network V C) (M : Network V D) : Network V (C ⊕ D) :=
  ⟨Sum.elim N.link M.link⟩

def combine (a : Send V K C P) (b : Send V K D Q) : Send V K (C ⊕ D) (P ⊕ Q)
  | .inl c,v,.inl p => a c v p
  | .inr d,v,.inr q => b d v q
  | _,_,_ => fun _ => 0

theorem recover {x y : K} (hx : Scaled N a x) (hy : Scaled M b y) (cop : IsCoprime x y) :
    AllPairs (overlay N M) (combine a b) := by
  obtain ⟨i,j,h⟩ := cop
  intro v w
  have u := (hx v w).includeTape (M := overlay N M) (b := combine a b)
    Sum.inl Sum.inl (fun _ => rfl) (fun _ _ _ => rfl)
  have t := (hy v w).includeTape (M := overlay N M) (b := combine a b)
    Sum.inr Sum.inr (fun _ => rfl) (fun _ _ _ => rfl)
  have g := Knows.mix i j u t
  simp only [← mul_assoc,← add_mul,h,one_mul] at g
  exact g

end ShiftNet

#print axioms ShiftNet.Knows.includeTape
#print axioms ShiftNet.overlay
#print axioms ShiftNet.combine
#print axioms ShiftNet.recover
