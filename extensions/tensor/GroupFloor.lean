import Flatten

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

variable [Fintype V]

/-- The alphabet may vary with the permutation. Only the indicated common prime is fixed. -/
def sharingPrime (p : ℕ) (G : Links V) (L : ℝ) :=
  univ.filter fun σ => ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A),
    p ∣ Fintype.card A ∧ ∃ b, 0 < b ∧ addCheap A G σ b L

theorem sharing_subset (p : ℕ) [Fact p.Prime] (L : ℝ) :
    sharingPrime p G L ⊆ feasible (ZMod p) G L := by
  intro σ h
  obtain ⟨A,g,t,ha,b,hb,cost⟩ := (mem_filter.mp h).2
  obtain ⟨k,hk,⟨D⟩⟩ := prime_section A p ha
  exact mem_filter.mpr ⟨mem_univ _,_,Nat.mul_pos hb hk,prime_cheap D σ cost⟩

theorem additive_count (plane : AllPlanes) {δ : ℝ} (hδ : 0 < δ) (deg : ℝ) :
    ∃ cutoff scale : ℝ, 0 < scale ∧ ∀ (p : ℕ) [Fact p.Prime] (V : Type)
      [Fintype V] [Nonempty V] (G : Links V), Bound G deg → cutoff ≤ (Fintype.card V:ℝ) →
        ((sharingPrime p G (scale*√(log (Fintype.card V)))).card:ℝ) <
          (Fintype.card V:ℝ)^(δ*Fintype.card V) := by
  obtain ⟨n,u,hu,h⟩ := permutation_floor plane hδ deg
  refine ⟨n,u,hu,?_⟩
  intro q _ T _ _ H g k
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (sharing_subset q _))) (h (ZMod q) T H g k)

theorem additive_floor [Fintype A] [Nontrivial A] [Nonempty V] (plane : AllPlanes)
    {d : ℝ} (hd : 1 ≤ d) (g : Bound G d) (hn : startSize d ≤ Fintype.card V)
    (b : ℕ) (hb : 0 < b) (h : addExchange A G b c) :
    rate d * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ c := by
  obtain ⟨p,hp,ha⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α:=A)).ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,⟨D⟩⟩ := prime_section A p ha
  have u := exchange_floor (plane (ZMod p)) hd G g hn (b*k) (Nat.mul_pos hb hk) _
    (prime_exchange D h)
  rw [Nat.cast_mul] at u
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ))
  linarith

end ShiftNet.Width

#print axioms ShiftNet.Width.sharing_subset
#print axioms ShiftNet.Width.additive_count
#print axioms ShiftNet.Width.additive_floor
