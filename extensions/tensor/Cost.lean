import Realize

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


include φ P in
theorem cross_cost [Infinite K] [AddCommGroup R] [DecidableEq R]
    (plane : PlaneInput K) (had : Admissible R K) (hm : large R)
    (g : Bound G d) (hd : 0 ≤ d) (hb : 0 < b) (hp : 0 < p)
    (hs : (d+1)^p + 1 ≤ budget R) :
    rows R * (rows R * b * p) / 2^100 < 2 * c + 2 * (rows R)^2 * b := by
  obtain ⟨H,hh⟩ := detects plane had hm
  let : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  obtain ⟨A,E,h⟩ := schedule φ P H g
  by_contra! he
  apply hh ((R × Fin b) × Fin p)
  apply h.obstruct g hd (finish P) (fun _ => rfl) H (localMap_turn H) _ hs
  rw [registers]
  have hcard : rows ((R × Fin b) × Fin p) = rows R * b * p := by
    simp [rows]
  rw [hcard]
  exact le_trans (by linarith [P.cost]) he

omit [Fintype R] in
theorem restrict_exchange (e : R ↪ V)
    (h : ExchangeCode B G b c) : Nonempty (Cross B G e b c) := by
  obtain ⟨Q⟩ := h
  exact ⟨Q.restrict (fun i : Slot R b => (e i.1,e i.2.1,i.2.2)) (by
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩
    simp [e.injective.eq_iff])⟩

end ShiftNet.Width

#print axioms ShiftNet.Width.cross_cost
#print axioms ShiftNet.Width.restrict_exchange
