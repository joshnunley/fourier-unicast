import ChangeField

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

open ShiftNet.Mixing
variable {B F : Type} [Field B] [Field F] {p : ℕ}

variable {V I : Type} [Fintype I] {G : Links V} {s t : I → V} {c L : ℝ}


variable [Fintype V]

def anyField (p : ℕ) (G : Links V) (L : ℝ) : Finset (Equiv.Perm V) :=
  univ.filter fun i => ∃ (B : Type) (_ : Field B) (_ : CharP B p), i ∈ feasible B G L

/-- A common coefficient field exists after taking the union across a characteristic.
Neither a common field of definition nor a common block length is assumed. -/
theorem common (S : Finset (Equiv.Perm V)) (h : S ⊆ anyField p G L) (hs : S.Nonempty) :
    ∃ (B : Type) (_ : Field B) (_ : CharP B p), S ⊆ feasible B G L := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    obtain ⟨B,b,bp,bi⟩ := (mem_filter.mp (h (mem_insert_self i _))).2
    rcases S.eq_empty_or_nonempty with rfl|z
    · exact ⟨B,b,bp,by simpa using bi⟩
    obtain ⟨F,u,fp,fu⟩ := ih (fun x hx => h (mem_insert_of_mem hx)) z
    obtain ⟨T,t,tp,⟨f⟩,⟨g⟩⟩ := amalgamate p B F
    refine ⟨T,t,tp,insert_subset (feasible_map f bi) ?_⟩
    exact fu.trans (feasible_map g)

open Real in
theorem characteristic_count (plane : AllPlanes) {δ : ℝ} (hδ : 0 < δ) (deg : ℝ) :
    ∃ cutoff scale : ℝ, 0 < scale ∧ ∀ (p : ℕ) (V : Type) [Fintype V] [Nonempty V]
      (G : Links V), Bound G deg → cutoff ≤ (Fintype.card V:ℝ) →
      ((anyField p G (scale*√(log (Fintype.card V)))).card:ℝ) <
        (Fintype.card V:ℝ)^(δ*Fintype.card V) := by
  obtain ⟨k,c,hc,h⟩ := permutation_floor plane hδ deg
  refine ⟨k,c,hc,?_⟩
  intro p W _ _ H d n
  let S := anyField p H (c*√(log (Fintype.card W)))
  rcases S.eq_empty_or_nonempty with he|z
  · unfold S at he
    rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨B,t,_,sb⟩ := common S Subset.rfl z
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sb)) (h B W H d n)

end ShiftNet.Width

#print axioms ShiftNet.Width.common
#print axioms ShiftNet.Width.characteristic_count
