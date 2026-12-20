import Rounds

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
variable {S I : Type} [Fintype S]
variable {A : Matrix S S K} {m p : ℕ}

open ShiftNet.Mixing
variable {V : Type} {G : Links V} {d : ℝ}

variable {B : Type} [Field B] {b : ℕ} {c : ℝ} {e : R ↪ V}

variable (φ : B →+* K) (P : Cross B G e b c) (H : Matrix R R K)


def first (P : Cross B G e b c) (a : P.E) : Register P := .inl a
def middle (P : Cross B G e b c) (i : Slot R b) : Register P := .inr (.inl i)
def second (P : Cross B G e b c) (a : P.E) : Register P := .inr (.inr (.inl a))
def finish (P : Cross B G e b c) (i : Slot R b) : Register P := .inr (.inr (.inr i))

abbrev can (φ : B →+* K) (P : Cross B G e b c) (H : Matrix R R K) :=
  Ready G (origin e) (plan P) (ledger φ P H)

theorem mid_ready (g : Bound G d) (i : Slot R b) :
    can φ P H (middle P i) (localMap b H i) := by
  apply Ready.total
  intro j
  let x : Slot R b := (j,i.1,i.2.2)
  apply substitute_decode φ (delta K) P _ _ x rfl
  · exact fun z hz => Ready.input z hz
  intro a ha
  exact earlier φ (delta K) P g a ha (first P) (fun _ => rfl) (fun _ => rfl)
    (Nat.lt_succ_of_le (max_time P a))

theorem mid_at (s : Register P) (hs : levels P+1 < (plan P).clock s)
    (i : Slot R b) (hi : e i.1 = (plan P).site s) :
    can φ P H s (localMap b H i) :=
  Ready.state (middle P i) ⟨hs,mem_insert.mpr (Or.inl hi)⟩

theorem result_ready (g : Bound G d) (i : Slot R b) :
    can φ P H (finish P i) (localMap b H (turn i)) := by
  apply substitute_decode φ (localMap b H) P _ _ (turn i) rfl
  · apply mid_at
    change levels P+1 < 2*levels P+3
    omega
  intro a ha
  apply earlier φ (localMap b H) P g a ha (second P) (fun _ => rfl) (fun _ => rfl)
  change levels P + 2 + P.tape.time a < 2 * levels P+3
  have := max_time P a
  omega

theorem schedule (g : Bound G d) :
    ∃ A E, Equations e G (plan P) A E (ledger φ P H) := by
  apply equations
  rintro (a|i|a|i)
  · exact send_event φ (delta K) P g (first P) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ h => h) a (fun j hj => Ready.input j hj)
  · exact mid_ready φ P H g i
  · apply send_event φ (localMap b H) P g (second P) (fun _ => rfl) (fun _ => rfl)
      (fun x y h => Nat.add_lt_add_left h (levels P+2)) a
    apply mid_at
    change levels P + 1 < levels P + 2 + P.tape.time a
    omega
  exact result_ready φ P H g i

end ShiftNet.Width

#print axioms ShiftNet.Width.mid_ready
#print axioms ShiftNet.Width.mid_at
#print axioms ShiftNet.Width.result_ready
#print axioms ShiftNet.Width.schedule
