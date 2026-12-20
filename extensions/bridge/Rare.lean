import Frequency

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Width
open ShiftNet.Mixing Real

/-- The code designer may select a characteristic after seeing the permutation.
The entire allowed set S is fixed before the uniform draw. -/
def Rare : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℝ, ∃ cutoff c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Links V), Bound G d →
      cutoff ≤ (Fintype.card V:ℝ) → ∀ S : Finset ℕ,
      (S.card:ℝ) ≤ (Fintype.card V:ℝ)^((ε/3)*Fintype.card V) →
      ((menu S G (c*√(log (Fintype.card V)))).card:ℝ) / Fintype.card (Equiv.Perm V)
        ≤ (Fintype.card V:ℝ)^((ε-1)*Fintype.card V)

theorem rare (hc : LinearCount) : Rare := by
  intro ε he d
  let t := ε/3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨k,c,cp,u⟩ := hc t ht d
  refine ⟨max k (exp (1/t)),c,cp,?_⟩
  intro V _ _ G bound big S size
  obtain ⟨large,lg⟩ := max_le_iff.mp big
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hlog : 1 ≤ log (Fintype.card V) * t := by
    rw [← div_le_iff₀ ht]
    exact (le_log_iff_exp_le hn).mpr lg
  rw [Fintype.card_perm,show ε = 3*t by unfold t; ring]
  exact factorial_tail hn hlog size
    (menu_count S (fun p => u p V G bound large))

end ShiftNet.Width

#print axioms ShiftNet.Width.Rare
#print axioms ShiftNet.Width.rare
