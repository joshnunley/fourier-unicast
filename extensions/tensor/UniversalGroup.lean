import Uniform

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


open Real

theorem uniform_additive [Fintype V] [Nonempty V] [Fintype A] [Nontrivial A]
    (plane : AllPlanes) {d : ℝ} (hd : 1 ≤ d) (g : Bound G d) (h4 : 4 ≤ Fintype.card V)
    (b : ℕ) (hb : 0 < b) (h : addExchange A G b c) :
    1/(2^116 * log (2*d)) * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ c := by
  obtain ⟨p,hp,ha⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α:=A)).ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,⟨D⟩⟩ := prime_section A p ha
  have u := uniform_exchange (plane (ZMod p)) hd g h4 (b*k) (Nat.mul_pos hb hk)
    (prime_exchange D h)
  rw [Nat.cast_mul] at u
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ))
  linarith

end ShiftNet.Width

#print axioms ShiftNet.Width.uniform_additive
