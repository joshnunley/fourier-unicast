import WireReduction
import Connecting
import Boxes

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

variable [Fintype V] {A : Type} [Fintype A] {G H : Links V} {k : ℕ} {L W : ℝ}
  {σ : A → Equiv.Perm V} {blocks : A → ℕ} {D : V → V → ℕ}

/-- Instantiate the boxes of the integer wiring plan by actual programs.
All coordinates are independent, and every transmission has a fixed time. -/
theorem Wiring.run (w : Wiring σ k L H D W)
    (p : ∀ a, Cheap K G (σ a) (blocks a) L) (d : ∀ a, blocks a ∣ k) :
    All K (fun i => G i ∪ H i) D W := by
  induction w with
  | family room =>
    exact (boxes p d room).extend (fun _ => subset_union_left) le_rfl
  | direct links =>
    exact (All.direct links).extend (fun _ => subset_union_right) le_rfl
  | @splice D E F R S l r π w _ _ left right ends ih1 ih2 =>
    let H' := fun i => (R i ∪ S i) ∪ extra (fun x y => π x = y) i
    let J := fun i => G i ∪ H' i
    have x : All K J D l := ih1.extend (by
      intro i j h
      exact (mem_union.mp h).elim (mem_union_left _)
        (fun e => mem_union_right _ (mem_union_left _ (mem_union_left _ e)))) le_rfl
    have y : All K J E r := ih2.extend (by
      intro i j h
      exact (mem_union.mp h).elim (mem_union_left _)
        (fun e => mem_union_right _ (mem_union_left _ (mem_union_right _ e)))) le_rfl
    apply x.connect y π w left right ends
    intro i j h
    exact (extra_on _ i j h).imp_right fun e => mem_union_right _ (mem_union_right _ e)

/-- One coordinate for each ordered pair and each position in its block. -/
def ExchangeCode (K : Type) [CommRing K] (G : Links V) (b : ℕ) (W : ℝ) :=
  Nonempty (Program K G (fun x : V × V × Fin b => x.1) (fun x => x.2.1) W)

theorem All.exchange {b : ℕ} (p : All K G D W) (h : ∀ i j, b ≤ D i j) :
    ExchangeCode K G b W := by
  apply p.assign
  intro i j
  unfold slots
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · rw [Fintype.sum_prod_type,sum_eq_single j]
    · simpa using h i j
    · intro v _ e
      simp [e]
    simp
  · intro v _ e
    simp [e]
  simp

variable {δ : ℝ}

/-- Uniform in the alphabet ring, degree, permutation family, programs and
block lengths. The constants p and cutoff depend only on the density exponent. -/
theorem code_reduction (d : 0 < δ) :
    ∃ (p : ℕ) (cutoff : ℝ), ∀ {U A K : Type} [Fintype U] [Fintype A]
      [Nonempty U] [Nonempty A] [CommRing K] (ρ : A → Equiv.Perm U), Function.Injective ρ →
      cutoff ≤ (Fintype.card U:ℝ) →
      (Fintype.card U:ℝ)^(δ*Fintype.card U) ≤ Fintype.card A →
      ∀ (G : Links U) (deg : ℝ), Bound G deg →
      ∀ blocks : A → ℕ, (∀ i, 0 < blocks i) → ∀ L : ℝ, 0 ≤ L →
      (∀ i, Cheap K G (ρ i) (blocks i) L) →
      ∃ (b : ℕ) (H : Links U), 0 < b ∧ (∀ i, G i ⊆ H i) ∧ Bound H (deg+p*(2+72/δ)) ∧
        ExchangeCode K H b (2*p*(Fintype.card U:ℝ)^2*b*(1+(6/δ)*L)) := by
  obtain ⟨p,n,w⟩ := wire_reduction d
  refine ⟨p,n,?_⟩
  intro U A K _ _ _ _ _ ρ inj size many G deg g lengths pos L l cheap
  obtain ⟨b,k,J,D,W,hb,_,div,wire,s,a,h⟩ := w ρ inj size many lengths pos L l
  exact ⟨b,_,hb,fun _ => subset_union_left,g.union a,
    ((wire.run cheap div).extend (fun _ => Subset.rfl) h).exchange (fun i j => (s i j).le)⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Wiring.run
#print axioms ShiftNet.Mixing.All.exchange
#print axioms ShiftNet.Mixing.code_reduction
