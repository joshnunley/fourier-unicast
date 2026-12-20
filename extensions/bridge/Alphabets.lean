import Rare

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Width
open ShiftNet.Mixing Real

variable {V : Type} [Fintype V] {G : Links V} {L : ℝ}

def smallAlphabet (G : Links V) (L X : ℝ) :=
  univ.filter fun σ => ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : Nontrivial A),
    (Fintype.card A : ℝ) ≤ X ∧ ∃ b, 0 < b ∧ addCheap A G σ b L

theorem small_subset (X : ℝ) :
    smallAlphabet G L X ⊆ menu (Icc 1 ⌊X⌋₊) G L := by
  intro σ h
  obtain ⟨A,a,t,u,size,z⟩ := (mem_filter.mp h).2
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α:=A)).ne'
  let : Fact p.Prime := ⟨hp⟩
  have big := (Nat.le_of_dvd (Fintype.card_pos (α:=A)) dv).trans (Nat.le_floor size)
  have cheap : σ ∈ sharingPrime p G L :=
    mem_filter.mpr ⟨mem_univ _,A,a,t,dv,z⟩
  refine mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hp.one_le,big⟩,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,ZMod p,inferInstance,inferInstance,sharing_subset p _ cheap⟩

/-- For almost all permutations even the finite abelian alphabet may be
chosen after seeing the request, up to the indicated size. -/
def RareAdditive : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℝ, ∃ cutoff c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Links V), Bound G d →
      cutoff ≤ (Fintype.card V:ℝ) →
      let n := (Fintype.card V:ℝ)
      ((smallAlphabet G (c*√(log n)) (n^((ε/3)*n))).card:ℝ) / Fintype.card (Equiv.Perm V)
        ≤ n^((ε-1)*n)

theorem rare_additive (hc : LinearCount) : RareAdditive := by
  intro ε he d
  obtain ⟨k,c,hc,g⟩ := rare hc ε he d
  refine ⟨k,c,hc,?_⟩
  intro W _ _ H degree big
  let n := (Fintype.card W:ℝ)
  let X := n^((ε/3)*n)
  have hs : ((Icc 1 ⌊X⌋₊).card:ℝ) ≤ X := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by unfold X n; positivity)
  exact le_trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (small_subset X))) (by positivity))
    (g W H degree big _ hs)

end ShiftNet.Width

#print axioms ShiftNet.Width.small_subset
#print axioms ShiftNet.Width.RareAdditive
#print axioms ShiftNet.Width.rare_additive
