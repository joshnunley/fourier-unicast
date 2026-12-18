import Links

/-! Replacing each vertex by an even cycle. The matching uses an offset so it stays disjoint from the cycle even for a loop. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P : Type} [Fintype C]

abbrev Plug (C : Type) := C × Bool
abbrev Expanded (V C : Type) := V × Plug C

namespace Cluster

def spin (V C : Type) [Fintype C] : Equiv.Perm (Expanded V C) where
  toFun
    | (v,c,false) => (v,c,true)
    | (v,c,true) => (v,roundTrip C c,false)
  invFun
    | (v,c,true) => (v,c,false)
    | (v,c,false) => (v,(roundTrip C).symm c,true)
  left_inv := by rintro ⟨v,c,_ | _⟩ <;> simp
  right_inv := by rintro ⟨v,c,_ | _⟩ <;> simp

def orbit (V C : Type) [Fintype C] : Rings (Prod.fst : Expanded V C → V) where
  next := spin V C
  same := by rintro ⟨v,c,_ | _⟩ <;> rfl
  reach := by
    rintro Q st ⟨v,c,b⟩ ⟨w,d,e⟩ rfl' h
    change v = w at rfl'
    subst w
    have inc (k : C) (g : Q (v,k,false)) : Q (v,roundTrip C k,false) :=
      st (v,k,true) (st _ g)
    have all (k : C) : Q (v,k,false) := by
      cases b
      · exact round_closed (fun i => Q (v,i,false)) inc c k h
      · exact round_closed (fun i => Q (v,i,false)) inc (roundTrip C c) k (st _ h)
    cases e
    · exact all d
    · exact st _ (all d)

variable (N : Network V C)

def mate : Expanded V C → Expanded V C
  | (v,c,false) => (N.link c v,roundTrip C c,true)
  | (v,c,true) => ((N.link ((roundTrip C).symm c)).symm v,(roundTrip C).symm c,false)

theorem twice (x : Expanded V C) : mate N (mate N x) = x := by
  rcases x with ⟨v,c,_ | _⟩ <;> simp [mate]

def pair : Equiv.Perm (Expanded V C) := ⟨mate N,mate N,twice N,twice N⟩

def graph : Network (Expanded V C) Bool where
  link b := if b then pair N else spin V C

lemma opposite (x : Expanded V C) (b : Bool) : ((graph N).link b x).2.2 = !x.2.2 := by
  rcases x with ⟨v,c,_ | _⟩ <;> cases b <;> rfl

theorem bipartite {x y : Expanded V C} (h : (graph N).adjacent x y) :
    x.2.2 ≠ y.2.2 := by
  obtain ⟨_,b,g|g⟩ := h
  · rw [← g,opposite]
    cases x.2.2 <;> decide
  · rw [← g,opposite]
    cases y.2.2 <;> decide

lemma nearby (x : Expanded V C) : (graph N).neighbors x =
    {spin V C x,(spin V C).symm x,mate N x} := by
  have diff (b : Bool) (v : Expanded V C) : (graph N).link b v ≠ v := by
    intro h
    have g := opposite N v b
    rw [h] at g
    cases z : v.2.2 <;> rw [z] at g <;> contradiction
  ext y
  rw [Network.mem_neighbors,mem_insert,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,(_|_),h|h⟩
    · exact .inl h.symm
    · exact .inr (.inl ((spin V C).eq_symm_apply.mpr h))
    · exact .inr (.inr h.symm)
    · exact .inr (.inr ((pair N).eq_symm_apply.mpr h))
  · rintro (rfl|rfl|rfl)
    · exact ⟨(diff false x).symm,false,.inl rfl⟩
    · have h : (graph N).link false ((spin V C).symm x) = x := (spin V C).apply_symm_apply _
      exact ⟨ne_of_eq_of_ne h.symm (diff false ((spin V C).symm x)),false,.inr h⟩
    · exact ⟨(diff true x).symm,true,.inl rfl⟩

end Cluster
end ShiftNet

#print axioms ShiftNet.Cluster.spin
#print axioms ShiftNet.Cluster.orbit
#print axioms ShiftNet.Cluster.mate
#print axioms ShiftNet.Cluster.twice
#print axioms ShiftNet.Cluster.pair
#print axioms ShiftNet.Cluster.graph
#print axioms ShiftNet.Cluster.opposite
#print axioms ShiftNet.Cluster.bipartite
#print axioms ShiftNet.Cluster.nearby
