import Arrivals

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

abbrev Slot (R : Type) (b : ℕ) := R × R × Fin b
abbrev Cross (B : Type) [Field B] (G : Links V) (e : R ↪ V) (b : ℕ) (c : ℝ) :=
  Program B G (fun j : Slot R b => e j.1) (fun j => e j.2.1) c

variable (φ : B →+* K) (P : Cross B G e b c) (H : Matrix R R K)


def localMap (b : ℕ) (H : Matrix R R K) (i : Slot R b) : Slot R b → K :=
  ∑ j, H i.2.1 j • delta K (j,i.1,i.2.2)

def turn (i : Slot R b) : Slot R b := (i.2.1,i.1,i.2.2)

theorem localMap_turn (i j : Slot R b) :
    localMap b H (turn i) j = copies (R × Fin b) H i j := by
  obtain ⟨i,u,v⟩ := i
  obtain ⟨j,w,z⟩ := j
  by_cases h : (u,v) = (w,z)
  · simp [localMap,turn,copies,Finset.sum_apply,delta,h,mul_ite]
  simp [localMap,turn,copies,Finset.sum_apply,delta,h]

abbrev Register (P : Cross B G e b c) := P.E ⊕ Slot R b ⊕ P.E ⊕ Slot R b

def origin (e : R ↪ V) (i : Slot R b) := e i.1

def levels (P : Cross B G e b c) := univ.sup P.tape.time

def plan (P : Cross B G e b c) : Layout V (Register P) where
  site := Sum.elim P.tape.send (Sum.elim (origin e) (Sum.elim P.tape.send (origin e)))
  clock := Sum.elim P.tape.time (Sum.elim (fun _ => levels P+1)
    (Sum.elim (fun a => levels P + 2 + P.tape.time a) (fun _ => 2 * levels P+3)))

def ledger (φ : B →+* K) (P : Cross B G e b c) (H : Matrix R R K) :
    Matrix (Register P) (Slot R b) K :=
  Matrix.of <| Sum.elim (fun a => substitute φ (delta K) (P.tape.value a))
    (Sum.elim (localMap b H)
      (Sum.elim (fun a => substitute φ (localMap b H) (P.tape.value a))
        (fun i => localMap b H (turn i))))

omit [Fintype R] in
theorem max_time (a : P.E) : P.tape.time a ≤ levels P :=
  le_sup (f:=P.tape.time) (mem_univ a)

theorem registers :
    rows (Register P) = 2 * (Fintype.card P.E : ℝ) + 2 * (rows R)^2 * b := by
  simp only [Register,Slot,rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul]
  ring

end ShiftNet.Width

#print axioms ShiftNet.Width.localMap_turn
#print axioms ShiftNet.Width.max_time
#print axioms ShiftNet.Width.registers
