import Machine

/-! An acyclic binary linear circuit. Gates can be named arbitrarily. The derivation condition rules out circular dependencies. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {I O A K : Type} [CommRing K]

inductive Built (arg : Bool → A → I ⊕ A) (val : I ⊕ A → Row I K) : I ⊕ A → Prop where
  | source (i : I) : Built arg val (.inl i)
  | gate (a : A) (b c : K) (left : Built arg val (arg false a))
      (right : Built arg val (arg true a))
      (eq : ∀ x, val (.inr a) x = b * val (arg false a) x + c * val (arg true a) x) :
      Built arg val (.inr a)

structure Circuit (I A O K : Type) [CommRing K] where
  arg : Bool → A → I ⊕ A
  val : I ⊕ A → Row I K
  source : ∀ i x, val (.inl i) x = x i
  build : ∀ w, Built arg val w
  read : O → I ⊕ A
  scale : O → K

namespace Circuit
variable (C : Circuit I A O K)

def run (x : I → K) (o : O) := C.scale o * C.val (C.read o) x

theorem relocate {V G : Type} {input : V → G} {arg : Bool → V → V} {signal : V → Row G K}
    (pos : I ⊕ A → V) (feed : (G → K) → (I → K))
    (live : ∀ i, Ready input arg signal (pos (.inl i)))
    (wires : ∀ b a, arg b (pos (.inr a)) = pos (C.arg b a))
    (data : ∀ w x, signal (pos w) x = C.val w (feed x)) (w : I ⊕ A) :
    Ready input arg signal (pos w) := by
  induction C.build w with
  | source i => exact live i
  | gate a b c _ _ eq ih jh =>
    refine Ready.gate _ b c (by rw [wires]; exact ih) (by rw [wires]; exact jh) ?_
    intro x
    rw [wires,wires,data,data,data,eq]

end Circuit

variable {V G : Type} {input : V → G} {arg : Bool → V → V} {signal : V → Row G K}

theorem Ready.scale {v w : V} (h : Ready input arg signal w)
    (same : ∀ b, arg b v = w) (c : K)
    (eq : ∀ x, signal v x = c * signal w x) : Ready input arg signal v := by
  refine Ready.gate v c 0 (by rw [same]; exact h) (by rw [same]; exact h) ?_
  intro x
  rw [same,eq,zero_mul,add_zero]

end ShiftNet

#print axioms ShiftNet.Built
#print axioms ShiftNet.Circuit
#print axioms ShiftNet.Circuit.run
#print axioms ShiftNet.Circuit.relocate
#print axioms ShiftNet.Ready.scale
