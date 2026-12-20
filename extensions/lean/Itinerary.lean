import Allocate

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

abbrev Route (w : V → V → V → ℕ) := Σ i, Σ u, Σ j, Fin (w i u j)

variable [Fintype V] {w : V → V → V → ℕ}

theorem route_count (w : V → V → V → ℕ) :
    Fintype.card (Route w) = ∑ i, ∑ u, ∑ j, w i u j := by
  simp only [Route,Fintype.card_sigma,Fintype.card_fin]

theorem route_slots (w : V → V → V → ℕ) (s d : V → V → V → V) (x y : V) :
    slots (fun p : Route w => s p.1 p.2.1 p.2.2.1) (fun p => d p.1 p.2.1 p.2.2.1) x y =
      ∑ i, ∑ u, ∑ j, if s i u j = x then if d i u j = y then w i u j else 0 else 0 := by
  have h (i u j : V) : (∑ _z : Fin (w i u j),
        if s i u j = x ∧ d i u j = y then (1:ℕ) else 0) =
      if s i u j = x then if d i u j = y then w i u j else 0 else 0 := by
    by_cases a : s i u j = x <;> by_cases b : d i u j = y <;> simp [a,b]
  simp only [slots,Fintype.sum_sigma,h]

theorem route_first (w : V → V → V → ℕ) (x y : V) :
    slots (fun p : Route w => p.1) (fun p => p.2.1) x y = ∑ j, w x y j := by
  rw [route_slots w (fun i _ _ => i) (fun _ u _ => u)]
  rw [sum_eq_single x]
  · simp only [if_true]
    rw [sum_eq_single y]
    · simp
    · intro i _ h
      simp [h]
    simp
  · intro i _ h
    simp [h]
  simp

theorem route_last (w : V → V → V → ℕ) (π : Equiv.Perm V) (x y : V) :
    slots (fun p : Route w => π p.2.1) (fun p => p.2.2.1) x y = ∑ i, w i (π.symm x) y := by
  rw [route_slots w (fun _ u _ => π u) (fun _ _ j => j)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (π.symm x)]
  · simp
  · intro a _ h
    have ne : π a ≠ x := fun e => h (π.eq_symm_apply.mpr e)
    simp [ne]
  simp

theorem route_ends (w : V → V → V → ℕ) (x y : V) :
    slots (fun p : Route w => p.1) (fun p => p.2.2.1) x y = ∑ u, w x u y := by
  rw [route_slots w (fun i _ _ => i) (fun _ _ j => j)]
  rw [sum_eq_single x]
  · simp
  · intro i _ h
    simp [h]
  simp

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.route_count
#print axioms ShiftNet.Mixing.route_slots
#print axioms ShiftNet.Mixing.route_first
#print axioms ShiftNet.Mixing.route_last
#print axioms ShiftNet.Mixing.route_ends
