import LongTrips
import OrdersAndTraffic

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long
open ShiftNet.Orders

/-- The payload of one call is forwarded unaltered on each successive hop.
A path of length zero represents a local operation and has no hop. -/
structure Call {X : Type} (G : X → X → Prop) where
  src : X
  dst : X
  len : ℕ
  path : Walk G src dst len

variable {X E : Type} {G : X → X → Prop}

abbrev Hop (c : E → Call G) := Σ e, Fin (c e).len

def wire (c : E → Call G) (x : Hop c) := (c x.1).path.segment x.2

def priority (c : E → Call G) (rank : E → ℕ) (L : ℕ) (x : Hop c) :=
  L * rank x.1 + x.2.val

/-- A calendar with period q, respecting both the upstream dependencies
and the order in which the hops of a single message are relayed. -/
structure Timed (c : E → Call G) (rank : E → ℕ) (q : ℕ) where
  tick : ℕ → Hop c → ℕ
  startup : ℕ
  periodic : ∀ b e, tick (b+1) e = tick b e + q
  unique : ∀ {b d e f}, wire c e = wire c f → tick b e = tick d f → b = d ∧ e = f
  ordered : ∀ b e f, rank e.1 < rank f.1 → tick b e < tick b f
  relay : ∀ b e i j, i < j → tick b ⟨e,i⟩ < tick b ⟨e,j⟩
  finish : ∀ B b, b < B → ∀ e, tick b e < startup + q*B

theorem schedule_paths [Fintype E] {q L : ℕ} (hq : 0 < q)
    (c : E → Call G) (bound : ∀ e, (c e).len ≤ L) (rank : E → ℕ) (slot : E → Fin q)
    (separate : ∀ e f i j, (c e).path.segment i = (c f).path.segment j →
      slot e = slot f → e = f) :
    Nonempty (Timed c rank q) := by
  let a (x : Hop c) := slot x.1
  have key (x y : Hop c) (eq : wire c x = wire c y) (u : a x = a y) : x = y := by
    rcases x with ⟨e,i⟩
    rcases y with ⟨f,j⟩
    have r : e = f := separate _ _ _ _ eq u
    subst f
    exact congrArg (Sigma.mk e) ((c e).path.once eq)
  obtain ⟨T⟩ := pipeline (priority c rank L) hq (show 0 < 1 by decide) a key
  refine ⟨⟨fun b e => T.tick b 0 e,T.startup,?_,?_,?_,?_,?_⟩⟩
  · intro b e; simpa using T.step b 0 e
  · intro b d e f eq u
    obtain ⟨h,_,w⟩ := T.clear eq u
    exact ⟨h,w⟩
  · intro b e f lt
    apply T.earlier
    have z := Nat.mul_le_mul_left L (show rank e.1+1 ≤ rank f.1 from lt)
    rw [Nat.mul_succ] at z
    exact lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le e.2.isLt (bound e.1)) _)
      (z.trans (Nat.le_add_right _ _))
  · intro b e i j lt
    exact T.earlier b 0 _ _ (Nat.add_lt_add_left lt _)
  intro B b lt e
  simpa using T.finish B b lt 0 e

namespace Base
variable {n : ℕ} (g : Base n) (k : ℕ)
variable {I : Type} (s : I × Bool ↪ Fin n) (u v : E → Fin n) (ok : ∀ e, u e = v e ∨ g.adj (u e) (v e))

abbrev Ticket (n : ℕ) (I E : Type) := ((I × Bool) × Fin n) ⊕ (Bool × E)

def trips : Ticket n I E → Call (g.link k)
  | .inl ((i,b),_) => ⟨_,_,2,g.leg k (s (i,b)) b⟩
  | .inr (_,e) => ⟨_,_,_,g.shuttle k (ok e)⟩

def stamp {q : ℕ} (a : E → Fin q) : Ticket n I E → Fin (n + 2*q)
  | .inl (_,j) => ⟨j.val,by omega⟩
  | .inr (false,e) => ⟨n + (a e).val, by omega⟩
  | .inr (true,e) => ⟨n + q + (a e).val, by omega⟩

theorem distinct {q : ℕ} (hk : 0 < k) (a : E → Fin q)
    (ha : ∀ e f, s(u e,v e) = s(u f,v f) → a e = a f → e = f) :
    ∀ e f i j, (g.trips k s u v ok e).path.segment i = (g.trips k s u v ok f).path.segment j →
      stamp a e = stamp a f → e = f := by
  rintro (⟨⟨x,b⟩,r⟩|⟨b,x⟩) (⟨⟨y,c⟩,l⟩|⟨c,y⟩) i j h e
  · have p := s.injective (show s (x,b) = s (y,c) from g.leg_equal k hk h)
    have w : r = l := Fin.ext (congrArg (@Fin.val (n+2*q)) e)
    rw [p,w]
  · cases c <;> simp [stamp,Fin.ext_iff] at e <;> omega
  · cases b <;> simp [stamp,Fin.ext_iff] at e <;> omega
  have p : s(u x,v x) = s(u y,v y) := g.shuttle_equal k (h:=ok x) (l:=ok y) h
  have extract (b c : Bool) (z : stamp (I:=I) (n:=n) a (.inr (b,x)) =
      stamp (I:=I) a (.inr (c,y))) : b = c ∧ a x = a y := by
    cases b <;> cases c <;> simp [stamp,Fin.ext_iff] at z ⊢ <;> omega
  have k' := extract b c e
  rw [k'.1,ha _ _ p k'.2]

theorem execute [Fintype E] [Fintype I] {q : ℕ} (hn : 0 < n) (hk : 0 < k)
    (a : E → Fin q) (ha : ∀ e f, s(u e,v e) = s(u f,v f) → a e = a f → e = f)
    (rank : Ticket n I E → ℕ) :
    Nonempty (Timed (g.trips k s u v ok) rank (n + 2*q)) := by
  refine schedule_paths (L:=k+2) (by omega) _ ?_ rank _ (g.distinct k s u v ok hk a ha)
  rintro (⟨⟨x,b⟩,r⟩|⟨b,x⟩)
  · exact Nat.le_add_left 2 k
  change length k _ _ ≤ _
  unfold length; split <;> omega

end Base
end ShiftNet.Long

#print axioms ShiftNet.Long.schedule_paths
#print axioms ShiftNet.Long.Base.execute
