import Schedule
import Links

/-! Two evaluations of the same schedule implement any permutation of vertex blocks. Only the local reindexing between evaluations depends on the permutation. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P A : Type} [Fintype V] [AddCommGroup A]
  {N : Network V C} {m : Send V ℤ C P}

namespace Schedule

def exchange (S : Schedule N m) (x : V → V → A) (j i : V) :=
  (S.decode i j).value (specialize A m) j x

theorem exchange_eq (S : Schedule N m) (x : V → V → A) (j i : V) :
    S.exchange x j i = x i j := by
  rw [exchange,S.recover]

def scatter (S : Schedule N m) (π : Equiv.Perm V) (x : V → V → A) (j w : V) :=
  S.exchange x j (π.symm w)

theorem permute (S : Schedule N m) (π : Equiv.Perm V) (x : V → V → A) (v j : V) :
    S.exchange (S.scatter π x) (π v) j = x v j := by
  simp only [exchange_eq,scatter,Equiv.symm_apply_apply]

end Schedule

omit [Fintype V] in
lemma Network.twice [Fintype C] (N : Network V C) (P : Type) [Fintype P]
    (v u : V) : N.load (P ⊕ P) v u = 2 * N.load P v u := by
  simp only [Network.load,Fintype.card_sum]
  ring

end ShiftNet

#print axioms ShiftNet.Schedule.exchange
#print axioms ShiftNet.Schedule.exchange_eq
#print axioms ShiftNet.Schedule.scatter
#print axioms ShiftNet.Schedule.permute
#print axioms ShiftNet.Network.twice
