import Itinerary

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

variable [Fintype V] {G H : Links V} {D E F : V → V → ℕ} {l r : ℝ}

omit [Fintype V] in
theorem All.extend (s : All K G D l) (h : ∀ i, G i ⊆ H i) (q : l ≤ r) : All K H D r := by
  obtain ⟨p⟩ := s
  exact ⟨p.expand h q⟩

theorem All.direct (h : onLinks G (fun i j => 0 < D i j)) :
    All K G D ((∑ i, ∑ j, D i j : ℕ) : ℝ) := by
  have c : Fintype.card (PairSlots D) = ∑ i, ∑ j, D i j := by
    simp only [PairSlots,Fintype.card_sigma,Fintype.card_fin]
  rw [← c]
  exact ⟨ShiftNet.Mixing.direct fun x => h x.1 x.2.1
    (Nat.zero_lt_of_lt x.2.2.isLt)⟩

theorem move_middle (K : Type) [CommRing K] (π : Equiv.Perm V) (w : V → V → V → ℕ)
    (left : ∀ i u, ∑ j, w i u j = D i u)
    (links : onLinks G (fun i j => π i = j)) :
    Nonempty (Program K G (fun x : Route w => x.2.1) (fun x => π x.2.1)
      (if π = Equiv.refl V then 0 else ((∑ i, ∑ j, D i j : ℕ):ℝ))) := by
  split
  · subst π
    exact ⟨stationary K G _⟩
  have e : Fintype.card (Route w) = ∑ i, ∑ j, D i j := by
    simp only [route_count,left]
  rw [← e]
  exact ⟨ShiftNet.Mixing.direct fun x => links _ _ rfl⟩

theorem All.connect (a : All K G D l) (b : All K G E r)
    (π : Equiv.Perm V) (w : V → V → V → ℕ)
    (left : ∀ i u, ∑ j, w i u j = D i u)
    (right : ∀ u j, ∑ i, w i u j = E (π u) j)
    (ends : ∀ i j, ∑ u, w i u j = F i j)
    (links : onLinks G (fun i j => π i = j)) :
    All K G F (l+r+if π = Equiv.refl V then 0 else ((∑ i, ∑ j, D i j : ℕ):ℝ)) := by
  obtain ⟨P⟩ := a.assign (s:=fun x : Route w => x.1) (d:=fun x => x.2.1)
    (fun i u => ((route_first w i u).trans (left i u)).le)
  obtain ⟨Q⟩ := b.assign (s:=fun x : Route w => π x.2.1) (d:=fun x => x.2.2.1) (by
    intro u j
    rw [route_last,right,π.apply_symm_apply])
  obtain ⟨R⟩ := move_middle K π w left links
  rw [add_right_comm]
  apply serve ((P.serial R).serial Q)
  exact fun i j => ((route_ends w i j).trans (ends i j)).ge

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.All.extend
#print axioms ShiftNet.Mixing.All.direct
#print axioms ShiftNet.Mixing.move_middle
#print axioms ShiftNet.Mixing.All.connect
