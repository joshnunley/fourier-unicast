import AllSizes
import Counting

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

open ShiftNet.Mixing
variable [Fintype V] [Fintype C] [Fintype P] {m : Send V ℤ C P}


def links (N : Network V C) := fun v => N.neighbors v

def active (S : Schedule N m) (e : Event V C P) := ∃ t, S.time e = some t

def book (K : Type) [CommRing K] (S : Schedule N m) : Tape V (V × V) K (Event V C P) where
  send e := e.2.1
  recv e := N.link e.1 e.2.1
  time e := (S.time e).getD 0
  value e := if active S e then (fun x => entry (specialize K m) e (Function.curry x))
    else fun _ => 0

def authorize (S : Schedule N m) (r : Event V C P → Prop) (v : V)
    (z : Recipe V C P) := z.allowed N (fun e => active S e ∧ r e) v

omit [Fintype C] [Fintype P] in
theorem available_row (S : Schedule N m) {r : Event V C P → Prop} {v : V}
    (z : Recipe V C P) (h : authorize S r v z) :
    Mixing.Local Prod.fst ((book K S).view r) v
      (fun x => z.value (specialize K m) v (Function.curry x)) := by
  induction z with
  | input w => exact .source (v,w) rfl
  | received e =>
    refine .received ⟨e,h.2.2,h.1,?_⟩
    simp only [book,Recipe.value,if_pos h.2.1]
  | mix a b f g l t =>
    simpa only [Recipe.value,zsmul_eq_mul] using
      Mixing.Local.mix (a:K) (b:K) (l h.1) (t h.2)

omit [Fintype C] [Fintype P] in
theorem ready_row (S : Schedule N m) (e : Event V C P) :
    Mixing.Local Prod.fst ((book K S).before e) ((book K S).send e) ((book K S).value e) := by
  by_cases he : active S e
  · have ha := he
    obtain ⟨t,ht⟩ := he
    have hh : authorize S (fun i => (book K S).time i < (book K S).time e)
        e.2.1 (S.emit e t ht) := by
      apply Recipe.mono _ _ (S.ready e t ht)
      rintro i ⟨u,hu,lt⟩
      exact ⟨⟨u,hu⟩,by simpa only [book,hu,ht,Option.getD_some] using lt⟩
    have a := available_row (K:=K) S _ hh
    rw [S.packet] at a
    simpa only [book,if_pos ha,Tape.before] using a
  simp only [book,if_neg he]
  exact .zero

def program (K : Type) [CommRing K] (S : Schedule N m) :
    Program K (links N) Prod.fst Prod.snd (Fintype.card (Event V C P):ℝ) where
  E := Event V C P
  tape := book K S
  link e := by
    by_cases h : e.2.1 = N.link e.1 e.2.1
    · exact .inl h
    exact .inr (N.mem_neighbors.mpr ⟨h,e.1,.inl rfl⟩)
  ready := ready_row S
  decode i := by
    have h : authorize S (fun _ => True) i.2 (S.decode i.1 i.2) :=
      Recipe.mono _ (fun _ e => ⟨e,trivial⟩) (S.done _ _)
    have a := available_row (K:=K) S _ h
    rw [S.recover] at a
    exact a
  cost := le_rfl

end ShiftNet.Orders

#print axioms ShiftNet.Orders.available_row
#print axioms ShiftNet.Orders.ready_row
#print axioms ShiftNet.Orders.program
