import Cluster

/-! One copy per pair of positions on the cycles. Every received scalar is broadcast around its own cycle once. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Cluster
variable {V C P K : Type} [CommRing K] [Fintype C]

abbrev Copies (V C P : Type) := (Plug C × Plug C) × ((C × P) ⊕ V)

def restrict (i j : Plug C) (x : Expanded V C → Expanded V C → K) (v w : V) := x (v,i) (w,j)

variable (N : Network V C) (m : Send V K C P)

def tape : Send (Expanded V C) K Bool (Copies V C P)
  | false, (v,_), ((i,j),.inr w) => fun x => restrict i j x v w
  | false, (v,_), ((i,j),.inl (c,p)) => fun x => m c ((N.link c).symm v) p (restrict i j x)
  | true, (v,_,_), ((i,j),.inl (c,p)) => fun x => m c v p (restrict i j x)
  | _, _, _ => fun _ => 0

lemma simulate (i j : Plug C) {v : V} {s : Signal V K} (h : Knows N m v s) :
    ∀ z : Plug C, Knows (graph N) (tape N m) (v,z) (fun x => s (restrict i j x)) := by
  induction h with
  | start v w =>
    intro z
    refine Knows.spread (orbit V C) false ((i,j),.inr w) rfl (v,i) (v,z) rfl _ ?_
      (Knows.start (v,i) (w,j))
    rintro ⟨a,b⟩ ha
    change a = v at ha
    subst a
    rfl
  | mix a b _ _ ih jh => exact fun z => Knows.mix a b (ih z) (jh z)
  | pass c v p _ ih =>
    intro z
    have y : Knows (graph N) (tape N m) (N.link c v,roundTrip C c,true)
        (fun x => m c v p (restrict i j x)) :=
      Knows.pass (N := graph N) (m := tape N m) true (v,c,false) ((i,j),.inl (c,p)) (ih (c,false))
    refine Knows.spread (orbit V C) false ((i,j),.inl (c,p)) rfl
      (N.link c v,roundTrip C c,true) (N.link c v,z) rfl _ ?_ y
    rintro ⟨a,b⟩ ha
    change a = N.link c v at ha
    subst a
    simp only [tape,Equiv.symm_apply_apply]

theorem expand (ok : AllPairs N m) : AllPairs (graph N) (tape N m) := by
  rintro ⟨v,i⟩ ⟨w,j⟩
  exact simulate N m i j (ok v w) j

end Cluster
end ShiftNet

#print axioms ShiftNet.Cluster.restrict
#print axioms ShiftNet.Cluster.tape
#print axioms ShiftNet.Cluster.simulate
#print axioms ShiftNet.Cluster.expand
