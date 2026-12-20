import LongClock

/-! An integer straight-line code whose individual messages follow simple paths.
Each derivation uses the same coefficients and inputs over all abelian groups.
Each use of a path sends its payload once on each of its edges. -/
noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long

abbrev Payload (J : Type) := ∀ (A : Type) [AddCommGroup A], (J → A) → A

variable {X J E : Type} {G : X → X → Prop}

def data (j : J) : Payload J := fun _ _ z => z j

inductive Legal (src : J → X) (c : E → Call G) (p : E → Payload J) (cut : E → Prop)
    (v : X) : Payload J → Prop where
  | zero : Legal src c p cut v (fun _ _ _ => 0)
  | input (j : J) (h : src j = v) : Legal src c p cut v (data j)
  | received (e : E) (d : (c e).dst = v) (earlier : cut e) : Legal src c p cut v (p e)
  | mix (a b : ℤ) {f h} (r : Legal src c p cut v f) (t : Legal src c p cut v h) :
      Legal src c p cut v (fun A _ z => a • f A z + b • h A z)

def Valid (src dst : J → X) (c : E → Call G) (p : E → Payload J) (rank : E → ℕ) :=
  (∀ e, Legal src c p (fun f => rank f < rank e) (c e).src (p e)) ∧
  (∀ j, Legal src c p (fun _ => True) (dst j) (data j))

/-- The schedule, derivations and physical calls are chosen before the alphabet. -/
def Service (G : X → X → Prop) (src dst : J → X) (q : ℕ) :=
  ∃ (E : Type) (_ : Fintype E) (c : E → Call G) (p : E → Payload J) (rank : E → ℕ),
    Valid src dst c p rank ∧ Nonempty (Timed c rank q)

namespace Base
variable {n : ℕ} (g : Base n) (k : ℕ)
variable {I P : Type} (s : I × Bool ↪ Fin n)
variable {N : Network (Fin n) Bool} {m : Send (Fin n) ℤ Bool P} (S : Schedule N m)
variable (π : Equiv.Perm (Fin n))

abbrev Old (n : ℕ) (P : Type) := Event (Fin n) Bool P
abbrev Box (n : ℕ) (I : Type) := I × Fin n

def put (b : Bool) (j : Box n I) := g.tip k (s (j.1,b))

def row (A : Type) [AddCommGroup A] (x : Box n I → A) (y j : Fin n) :=
  if h : ∃ i, s (i,false) = y then x (h.choose,j) else 0

theorem row_at (A : Type) [AddCommGroup A] (x : Box n I → A) (i : I) (j : Fin n) :
    row s A x (s (i,false)) j = x (i,j) := by
  have h : ∃ u, s (u,false) = s (i,false) := ⟨i,rfl⟩
  rw [row,dite_eq_left h,(Prod.mk.inj (s.injective h.choose_spec)).1]

def matrix (b : Bool) (A : Type) [AddCommGroup A] (x : Box n I → A) :=
  if b then S.scatter π (row s A x) else row s A x

def payload : Ticket n I (Old n P) → Payload (Box n I)
  | .inl ((i,false),j) => data (i,j)
  | .inl ((i,true),j) => fun A _ x => S.exchange (matrix s S π true A x) (s (i,true)) j
  | .inr (b,e) => if S.time e = none then fun _ _ _ => 0 else
      fun A _ x => entry (specialize A m) e (matrix s S π b A x)

def phase [Fintype P] := univ.sup (fun e => (S.time e).getD 0) + 1

def level [Fintype P] : Ticket n I (Old n P) → ℕ
  | .inl ((_,false),_) => 0
  | .inl ((_,true),_) => 2*phase S + 1
  | .inr (b,e) => (if b then phase S else 0) + (S.time e).getD 0 + 1

theorem before [Fintype P] (e : Old n P) : (S.time e).getD 0 < phase S :=
  Nat.lt_succ_of_le (le_sup (s:=univ) (f:=fun e => (S.time e).getD 0) (mem_univ e))

def fromOld (e : Old n P) := e.2.1
def toOld (N : Network (Fin n) Bool) (e : Old n P) := N.link e.1 e.2.1

variable (good : ∀ e : Old n P, fromOld e = toOld N e ∨ g.adj (fromOld e) (toOld N e))

def ready (cut : Ticket n I (Old n P) → Prop) (x : Fin n) :=
  Legal (g.put k s false) (g.trips k s fromOld (toOld N) good) (payload s S π) cut (g.root k x)

theorem first (cut : Ticket n I (Old n P) → Prop)
    (inputs : ∀ i j, cut (.inl ((i,false),j))) (x j : Fin n) :
    g.ready k s S π good cut x (fun A _ z => matrix s S π false A z x j) := by
  by_cases h : ∃ i, s (i,false) = x
  · obtain ⟨i,rfl⟩ := h
    simp only [matrix,Bool.false_eq_true,↓reduceIte,row_at]
    exact .received (Sum.inl ((i,false),j) : Ticket n I (Old n P)) rfl (inputs i j)
  simp only [matrix,Bool.false_eq_true,↓reduceIte,row,dite_eq_right h]
  exact .zero

theorem evaluate (cut : Ticket n I (Old n P) → Prop) (x : Fin n) (b : Bool)
    (inputs : ∀ j, g.ready k s S π good cut x (fun A _ z => matrix s S π b A z x j))
    (r : Recipe (Fin n) Bool P)
    (h : r.allowed N (fun e => S.time e ≠ none ∧ cut (.inr (b,e))) x) :
    g.ready k s S π good cut x
      (fun A _ z => r.value (specialize A m) x (matrix s S π b A z)) := by
  induction r with
  | input j => exact inputs j
  | received e =>
    obtain ⟨dest,he,hc⟩ := h
    have recv : (g.trips k s fromOld (toOld N) good (.inr (b,e))).dst = g.root k x :=
      congrArg (g.root k) dest
    have got : g.ready k s S π good cut x (payload s S π (.inr (b,e))) := .received _ recv hc
    simpa only [payload,ite_eq_right he,Recipe.value] using got
  | mix a b _ _ hl hr => exact .mix a b (hl h.1) (hr h.2)

end Base
end ShiftNet.Long
#print axioms ShiftNet.Long.Base.evaluate
