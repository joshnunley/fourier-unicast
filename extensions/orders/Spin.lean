import Degree

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

variable {A : Type} (f : A → V) (r : Rings f) (π : Equiv.Perm A)


def spin : Equiv.Perm (A × Bool) where
  toFun
    | (a,false) => (a,true)
    | (a,true) => (r.next a,false)
  invFun
    | (a,true) => (a,false)
    | (a,false) => (r.next.symm a,true)
  left_inv := by rintro ⟨a,_|_⟩ <;> simp
  right_inv := by rintro ⟨a,_|_⟩ <;> simp

def loops : Rings (fun z : A × Bool => f z.1) where
  next := spin f r
  same := by rintro ⟨a,_|_⟩; exact rfl; exact r.same _
  reach := by
    rintro Q st ⟨a,b⟩ ⟨c,d⟩ eq h
    have inc (k : A) (g : Q (k,false)) : Q (r.next k,false) :=
      st (k,true) (st _ g)
    have u : Q (c,false) := by
      cases b
      · exact r.reach _ inc a c eq h
      exact r.reach _ inc (r.next a) c ((r.same _).trans eq) (st _ h)
    cases d
    · exact u
    exact st _ u

def step : A × Bool → A × Bool
  | (a,false) => (r.next (π a),true)
  | (a,true) => (π.symm (r.next.symm a),false)

theorem twice (x : A × Bool) : step f r π (step f r π x) = x := by
  rcases x with ⟨a,_|_⟩ <;> simp [step]

def pair : Equiv.Perm (A × Bool) := ⟨step f r π,step f r π,twice f r π,twice f r π⟩

end ShiftNet.Orders

#print axioms ShiftNet.Orders.loops
#print axioms ShiftNet.Orders.twice
#print axioms ShiftNet.Orders.pair
