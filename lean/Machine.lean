import Protocol

/-! Binary programs with fixed dependencies and coefficients depending on a shift. Every signal has a finite derivation. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G R K : Type} [AddCommGroup G] [CommRing K]

abbrev Cell (G R : Type) := G × R
abbrev Node (G R : Type) := Cell G R × Bool
abbrev Local (R : Type) := R × Bool
abbrev Lane (G R : Type) := G × Local R × Local R
abbrev Packet (G R : Type) := Bool × Lane G R
abbrev Port := Bool ⊕ Bool

def node (g : G) (i : Local R) : Node G R := ((g,i.1),i.2)
def groupOf (v : Node G R) : G := v.1.1
def localOf (v : Node G R) : Local R := (v.1.2,v.2)

abbrev Row (G K : Type) := (G → K) → K

inductive Ready {A : Type} (input : A → G) (arg : Bool → A → A) (value : A → Row G K) :
    A → Prop where
  | source (a : A) (eq : ∀ x, value a x = x (input a)) : Ready input arg value a
  | zero (a : A) (eq : ∀ x, value a x = 0) : Ready input arg value a
  | gate (a : A) (b c : K) (left : Ready input arg value (arg false a))
      (right : Ready input arg value (arg true a))
      (eq : ∀ x, value a x = b * value (arg false a) x + c * value (arg true a) x) :
      Ready input arg value a

structure Machine (G R K : Type) [AddCommGroup G] [CommRing K] where
  arg : Bool → Cell G R → Cell G R
  value : G → Cell G R → Row G K
  output : R
  eval : ∀ d a, Ready Prod.fst arg (value d) a
  shift : ∀ d g x, value d (g,output) x = x (g - d)

namespace Machine
variable (M : Machine G R K)

def fan (b : Bool) (v : Node G R) : Cell G R :=
  if v.2 then M.arg b v.1 else v.1

def swapSides : Equiv.Perm (Node G R) :=
  ⟨fun v => (v.1,!v.2), fun v => (v.1,!v.2), by intro v; simp, by intro v; simp⟩

variable [Fintype G] [Fintype R]

def net : Network (Node G R) Port where
  link
    | .inl false => (rings groupOf).next
    | .inl true => swapSides
    | .inr b => (rings (M.fan b)).next

def vector (l : Lane G R) (x : Node G R → Node G R → K) (g : G) :=
  x (node g l.2.1) (node (g+l.1) l.2.2)

def cellSignal (a : Cell G R) (l : Lane G R) : Signal (Node G R) K :=
  fun x => M.value l.1 a (vector l x)

def messages : Send (Node G R) K Port (Packet G R)
  | .inl false, v, (false,l) => fun x => vector l x (groupOf v)
  | .inl false, v, (true,l) =>
      fun x => x (node (groupOf v - l.1) l.2.1) (node (groupOf v) l.2.2)
  | .inl true, v, (b,l) => M.cellSignal (M.arg b v.1) l
  | .inr b, v, (_,l) => M.cellSignal (M.fan b v) l

end Machine
end ShiftNet

#print axioms ShiftNet.node
#print axioms ShiftNet.groupOf
#print axioms ShiftNet.localOf
#print axioms ShiftNet.Ready
#print axioms ShiftNet.Machine
#print axioms ShiftNet.Machine.fan
#print axioms ShiftNet.Machine.swapSides
#print axioms ShiftNet.Machine.net
#print axioms ShiftNet.Machine.vector
#print axioms ShiftNet.Machine.cellSignal
#print axioms ShiftNet.Machine.messages
