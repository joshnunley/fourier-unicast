import Causal

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

variable {G : Links V} {s u d : I → V} {a b : ℝ}

/-- Make every send of the second program strictly later than every
send of the first, then replace its source symbols by the first decoders. -/
def Program.serial (P : Program K G s u a) (Q : Program K G u d b) :
    Program K G s d (a+b) := by
  let gap := (∑ i, P.tape.time i) + 1
  have earlier (i) (j) : P.tape.time i < gap + Q.tape.time j := by
    have k := single_le_sum (s:=univ) (f:=P.tape.time)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold gap
    omega
  let T : Tape V I K (P.E ⊕ Q.E) := ⟨Sum.elim P.tape.send Q.tape.send,
    Sum.elim P.tape.recv Q.tape.recv,
    Sum.elim P.tape.time (fun j => gap + Q.tape.time j),
    Sum.elim P.tape.value Q.tape.value⟩
  have run {v : V} {f : Message I K} {p : Q.E → Prop}
      {q : P.E ⊕ Q.E → Prop} (l : ∀ e, q (.inl e)) (r : ∀ j, p j → q (.inr j))
      (h : Local u (Q.tape.view p) v f) : Local s (T.view q) v f := by
    apply h.bind id
    · intro i
      apply (P.decode i).lift
      rintro _ _ ⟨e,_,rfl,rfl⟩
      exact ⟨.inl e,l e,rfl,rfl⟩
    rintro _ _ ⟨e,he,rfl,rfl⟩
    exact .received ⟨.inr e,r e he,rfl,rfl⟩
  refine ⟨P.E ⊕ Q.E,T,?_,?_,?_,?_⟩
  · rintro (e|e)
    · exact P.link e
    exact Q.link e
  · rintro (e|e)
    · apply (P.ready e).lift
      rintro _ _ ⟨i,z,rfl,rfl⟩
      exact ⟨.inl i,z,rfl,rfl⟩
    exact run (fun i => earlier i e) (fun _ h => Nat.add_lt_add_left h gap) (Q.ready e)
  · exact fun i => run (fun _ => trivial) (fun _ _ => trivial) (Q.decode i)
  rw [Fintype.card_sum,Nat.cast_add]
  exact add_le_add P.cost Q.cost

/-- A single simultaneous round, including harmless local copies. -/
def direct [Fintype I] (h : ∀ i, s i = d i ∨ d i ∈ G (s i)) :
    Program K G s d (Fintype.card I : ℝ) where
  E := I
  tape := ⟨s,d,fun _ => 0,readAt K⟩
  link := h
  ready i := .source i rfl
  decode i := .received ⟨i,trivial,rfl,rfl⟩
  cost := le_rfl

def stationary (K : Type) [CommRing K] (G : Links V) (s : I → V) :
    Program K G s s 0 where
  E := Empty
  tape := ⟨Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩
  link e := e.elim
  ready e := e.elim
  decode i := .source i rfl
  cost := by simp

/-- The input sets and the event sets of the components are disjoint.
They use the same links, so scalar communication costs add. -/
def Program.parallel {A : Type} [Fintype A] {M : A → Type}
    {l r : ∀ a, M a → V} {c : A → ℝ}
    (P : ∀ a, Program K G (l a) (r a) (c a)) :
    Program K G (fun i : Σ a, M a => l i.1 i.2)
      (fun i => r i.1 i.2) (∑ a, c a) := by
  let x (a : A) (y : (Σ a, M a) → K) (i : M a) := y ⟨a,i⟩
  let T : Tape V (Σ a, M a) K (Σ a, (P a).E) :=
    ⟨fun e => (P e.1).tape.send e.2,fun e => (P e.1).tape.recv e.2,
    fun e => (P e.1).tape.time e.2,fun e y => (P e.1).tape.value e.2 (x e.1 y)⟩
  have run (a : A) {v : V} {f : Message (M a) K} {p : (P a).E → Prop}
      {q : (Σ z, (P z).E) → Prop} (r : ∀ i, p i → q ⟨a,i⟩)
      (h : Local (l a) ((P a).tape.view p) v f) :
      Local (fun i : Σ a, M a => l i.1 i.2) (T.view q) v (fun y => f (x a y)) := by
    apply h.bind (x a)
    · exact fun i => .source (Sigma.mk (β:=M) a i) rfl
    rintro _ _ ⟨i,m,rfl,rfl⟩
    exact .received ⟨⟨a,i⟩,r i m,rfl,rfl⟩
  refine ⟨_,T,fun e => (P e.1).link e.2,?_,?_,?_⟩
  · exact fun e => run e.1 (fun _ h => h) ((P e.1).ready e.2)
  · exact fun i => run i.1 (q:=fun _ => True) (p:=fun _ => True) (fun _ h => h) ((P i.1).decode i.2)
  rw [Fintype.card_sigma,Nat.cast_sum]
  exact sum_le_sum fun a _ => (P a).cost

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Program.serial
#print axioms ShiftNet.Mixing.direct
#print axioms ShiftNet.Mixing.stationary
#print axioms ShiftNet.Mixing.Program.parallel
