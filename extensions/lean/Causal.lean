import WireGraph
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-! A fixed causal linear code with a cost for each scalar sent.
Signals are functions of the entire input. Their derivations specify
which linear operations and earlier transmissions make them available. -/

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

abbrev Message (I K : Type) := (I → K) → K

def readAt (K : Type) (i : I) : Message I K := fun x => x i

inductive Local (s : I → V) (past : V → Message I K → Prop)
    (v : V) : Message I K → Prop where
  | zero : Local s past v (fun _ => 0)
  | source (i : I) (atSource : s i = v) : Local s past v (readAt K i)
  | received {f : Message I K} (h : past v f) : Local s past v f
  | mix {f g} (a b : K) (x : Local s past v f) (y : Local s past v g) :
      Local s past v (fun z => a * f z + b * g z)

structure Tape (V I K E : Type) where
  send : E → V
  recv : E → V
  time : E → ℕ
  value : E → Message I K

variable {E : Type}

def Tape.view (T : Tape V I K E) (p : E → Prop) (v : V) (f : Message I K) :=
  ∃ e, p e ∧ T.recv e = v ∧ T.value e = f

def Tape.before (T : Tape V I K E) (e : E) :=
  T.view (fun a => T.time a < T.time e)

def Tape.after (T : Tape V I K E) := T.view (fun _ => True)

structure Program (K : Type) [CommRing K] (G : Links V) (s d : I → V) (c : ℝ) where
  E : Type
  [finite : Fintype E]
  tape : Tape V I K E
  link : ∀ e, tape.send e = tape.recv e ∨ tape.recv e ∈ G (tape.send e)
  ready : ∀ e, Local s (tape.before e) (tape.send e) (tape.value e)
  decode : ∀ i, Local s tape.after (d i) (readAt K i)
  cost : (Fintype.card E : ℝ) ≤ c

attribute [instance] Program.finite

variable {G H : Links V} {s d : I → V} {c c' : ℝ}

theorem Local.bind {p : V → Message I K → Prop} {q : V → Message J K → Prop}
    {t : J → V} {v : V} {f : Message I K} (h : Local s p v f)
    (x : (J → K) → I → K)
    (start : ∀ i, Local t q (s i) (fun y => x y i))
    (events : ∀ u g, p u g → Local t q u (fun y => g (x y))) :
    Local t q v (fun y => f (x y)) := by
  induction h with
  | zero => exact .zero
  | source i h => exact h ▸ start i
  | received h => exact events _ _ h
  | mix a b _ _ l r => exact .mix a b l r

theorem Local.lift {p q : V → Message I K → Prop} {v : V} {f : Message I K}
    (h : Local s p v f) (e : ∀ u g, p u g → q u g) : Local s q v f :=
  h.bind id (fun i => .source i rfl) (fun u g a => .received (e u g a))

def Program.expand (P : Program K G s d c)
    (e : ∀ i, G i ⊆ H i) (b : c ≤ c') : Program K H s d c' where
  E := P.E
  tape := P.tape
  link a := (P.link a).imp_right (fun h => e _ h)
  ready := P.ready
  decode := P.decode
  cost := P.cost.trans b

/-- Zero unused inputs and keep each wanted symbol on its old source. -/
def Program.restrict (P : Program K G s d c) (f : J → I) (inj : Function.Injective f) :
    Program K G (s ∘ f) (d ∘ f) c := by
  let x (y : J → K) (i : I) := if e : ∃ j, f j = i then y e.choose else 0
  have take (j : J) : (fun y => x y (f j)) = readAt K j := by
    funext y
    have h : ∃ u, f u = f j := ⟨j,rfl⟩
    simp only [x,dif_pos h,inj h.choose_spec,readAt]
  let T : Tape V J K P.E := ⟨P.tape.send,P.tape.recv,P.tape.time,
    fun e y => P.tape.value e (x y)⟩
  have source (q : V → Message J K → Prop) (i : I) : Local (s ∘ f) q (s i) (fun y => x y i) := by
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      rw [take]
      exact .source j rfl
    simp only [x,dif_neg h]
    exact .zero
  have relay (r : P.E → Prop) : ∀ v g, P.tape.view r v g →
      Local (s ∘ f) (T.view r) v (fun y => g (x y)) := by
    rintro _ _ ⟨e,b,rfl,rfl⟩
    exact .received ⟨e,b,rfl,rfl⟩
  refine ⟨P.E,T,P.link,fun e => (P.ready e).bind x (source _) (relay _),?_ ,P.cost⟩
  intro j
  rw [← take]
  exact (P.decode (f j)).bind x (source _) (relay _)

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Local.bind
#print axioms ShiftNet.Mixing.Local.lift
#print axioms ShiftNet.Mixing.Program.expand
#print axioms ShiftNet.Mixing.Program.restrict
