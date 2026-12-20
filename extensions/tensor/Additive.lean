import Section

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open ShiftNet.Mixing
variable {V I A B : Type} [AddCommGroup A] {k p : ℕ}
variable {G : Links V} {s t : I → V} {c : ℝ}


/-- Finite sums of arbitrary additive maps of available symbols.
For a finite list of inputs this also expresses any additive map on their product. -/
inductive AddLocal (s : I → V) (past : V → Message I A → Prop)
    (v : V) : Message I A → Prop where
  | zero : AddLocal s past v (fun _ => 0)
  | source (i : I) (h : s i = v) : AddLocal s past v (readAt A i)
  | packet {f} (hf : past v f) : AddLocal s past v f
  | add {f g} (x : AddLocal s past v f) (y : AddLocal s past v g) :
      AddLocal s past v (fun z => f z + g z)
  | apply {f} (u : A →+ A) (x : AddLocal s past v f) :
      AddLocal s past v (fun z => u (f z))

structure AddProgram (A : Type) [AddCommGroup A] (G : Links V) (s t : I → V) (c : ℝ) where
  E : Type
  [finite : Fintype E]
  tape : Tape V I A E
  link : ∀ e, tape.send e = tape.recv e ∨ tape.recv e ∈ G (tape.send e)
  ready : ∀ e, AddLocal s (tape.before e) (tape.send e) (tape.value e)
  decode : ∀ i, AddLocal s tape.after (t i) (readAt A i)
  cost : (Fintype.card E:ℝ) ≤ c

attribute [instance] AddProgram.finite

variable (D : Section A K k)

def inputs (x : I × Fin k → K) (i : I) := D.pack (fun a => x (i,a))

def valid (f : Message I A) :=
  ∀ x : I × Fin k → K, ∃ u, f (inputs D x) = D.pack u

theorem valid_local {past : V → Message I A → Prop} {v : V} {f : Message I A}
    (h : AddLocal s past v f) (good : ∀ g, past v g → valid D g) : valid D f := by
  intro x
  induction h with
  | zero => exact ⟨0,(map_zero _).symm⟩
  | source i _ => exact ⟨fun a => x (i,a),rfl⟩
  | packet hg => exact good _ hg x
  | add _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a+b,by simp only [ha,hb,map_add]⟩
  | apply u _ w =>
    obtain ⟨a,ha⟩ := w
    obtain ⟨M,hM⟩ := D.stable u
    exact ⟨M *ᵥ a,by simp only [ha,hM]⟩

theorem valid_event (P : AddProgram A G s t c) (e : P.E) : valid D (P.tape.value e) := by
  suffices h : ∀ n a, P.tape.time a < n → valid D (P.tape.value a) from h _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro a ha
    apply valid_local D (P.ready a)
    rintro _ ⟨j,h,_,rfl⟩
    exact ih j (lt_of_lt_of_le h (Nat.le_of_lt_succ ha))

def coord (f : Message I A) (a : Fin k) : Message (I × Fin k) K :=
  fun x => Function.invFun D.pack (f (inputs D x)) a

theorem coord_read (i : I) (a : Fin k) :
    coord D (readAt A i) a = readAt K (i,a) := by
  funext x
  exact congrFun (Function.leftInverse_invFun D.injective (fun b => x (i,b))) a

end ShiftNet.Width

#print axioms ShiftNet.Width.valid_local
#print axioms ShiftNet.Width.valid_event
#print axioms ShiftNet.Width.coord_read
