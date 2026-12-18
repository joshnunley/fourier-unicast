import Machine

/-! A collection lane, a distribution lane, and the propagation of the two gate arguments. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G R K : Type} [AddCommGroup G] [CommRing K] [Fintype G] [Fintype R]

namespace Machine
variable (M : Machine G R K)

lemma gather (a : Cell G R) (l : Lane G R) :
    Knows M.net M.messages (a,false) (fun x => vector l x a.1) := by
  apply Knows.spread (N := M.net) (m := M.messages) (rings groupOf) (.inl false) (false,l) rfl
    (node a.1 l.2.1) (a,false) rfl
  · intro v hv
    change groupOf v = a.1 at hv
    simp only [messages,hv]
  · exact Knows.start _ _

lemma deliver (b : Bool) (a : Cell G R) (l : Lane G R)
    (h : Knows M.net M.messages (M.arg b a,false) (M.cellSignal (M.arg b a) l)) :
    Knows M.net M.messages (a,false) (M.cellSignal (M.arg b a) l) := by
  have mid : Knows M.net M.messages (a,true) (M.cellSignal (M.arg b a) l) := by
    apply Knows.spread (N := M.net) (m := M.messages) (rings (M.fan b)) (.inr b) (false,l) rfl (M.arg b a,false) (a,true) rfl _ _ h
    intro v hv
    change M.fan b v = M.arg b a at hv
    simp only [messages,hv]
  exact Knows.pass (N := M.net) (m := M.messages) (.inl true) (a,true) (b,l) mid

lemma compute (a : Cell G R) (l : Lane G R) :
    Knows M.net M.messages (a,false) (M.cellSignal a l) := by
  unfold cellSignal
  induction M.eval l.1 a with
  | source a eq =>
    simpa only [eq] using M.gather a l
  | zero a eq =>
    simp only [eq]
    exact Knows.zero _
  | gate a b c _ _ eq ih jh =>
    have left := M.deliver false a l ih
    have right := M.deliver true a l jh
    simpa only [cellSignal,eq] using Knows.mix b c left right

theorem all_pairs : AllPairs M.net M.messages := by
  rintro ⟨⟨g,i⟩,b⟩ ⟨⟨h,j⟩,c⟩
  let l : Lane G R := (h-g,(i,b),(j,c))
  let a : Cell G R := (h,M.output)
  apply Knows.spread (N := M.net) (m := M.messages) (rings groupOf) (.inl false) (true,l) rfl (a,false) ((h,j),c) rfl
  · intro v hv
    change groupOf v = h at hv
    simp [messages,hv,l,node]
  · have got := M.compute a l
    unfold cellSignal at got
    simpa [shift,vector,l,a,node] using got

end Machine
end ShiftNet

#print axioms ShiftNet.Machine.gather
#print axioms ShiftNet.Machine.deliver
#print axioms ShiftNet.Machine.compute
#print axioms ShiftNet.Machine.all_pairs
