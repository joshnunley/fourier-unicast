import Sharp

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Mixing
variable {V I K : Type} [CommRing K] {G : Links V} {s d : I → V} {c : ℝ}

namespace Program
variable (P : Program K G s d c)

/-- Only transmissions with different endpoints consume network capacity. -/
abbrev Wire := {e : P.E // P.tape.send e ≠ P.tape.recv e}

def externalTape : Tape V I K P.Wire where
  send e := P.tape.send e
  recv e := P.tape.recv e
  time e := P.tape.time e
  value e := P.tape.value e

/-- Expand references to local computations in strictly decreasing time. -/
theorem substitute (q : P.E → Prop)
    (earlier : ∀ a b, P.tape.time a < P.tape.time b → q b → q a) :
    ∀ v f, P.tape.view q v f →
      Local s (P.externalTape.view (fun e => q e)) v f := by
  let allowed := P.externalTape.view (fun e => q e)
  have induction_step (n : ℕ) : ∀ e, P.tape.time e < n → q e →
      Local s allowed (P.tape.recv e) (P.tape.value e) := by
    induction n with
    | zero => intro _ h; omega
    | succ k ih =>
      intro e he hq
      by_cases eq : P.tape.send e = P.tape.recv e
      · rw [← eq]
        apply (P.ready e).bind id (fun i => .source i rfl)
        rintro _ _ ⟨a,lt,rfl,rfl⟩
        exact ih a (lt_of_lt_of_le lt (Nat.le_of_lt_succ he)) (earlier a e lt hq)
      exact .received ⟨⟨e,eq⟩,hq,rfl,rfl⟩
  rintro _ _ ⟨e,h,rfl,rfl⟩
  exact induction_step _ e (Nat.lt_succ_self _) h

def externalOnly : Program K G s d (Fintype.card P.Wire:ℝ) where
  E := P.Wire
  tape := P.externalTape
  link e := P.link e
  ready e := (P.ready e).bind id (fun i => .source i rfl)
    (P.substitute (fun a => P.tape.time a < P.tape.time e) (fun _ _ => lt_trans))
  decode i := (P.decode i).bind id (fun j => .source j rfl)
    (P.substitute (fun _ => True) (by simp))
  cost := le_rfl

end Program
end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Program.substitute
#print axioms ShiftNet.Mixing.Program.externalOnly
