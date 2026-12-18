import Protocol
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Merge channels between the same two vertices. The budget counts both orientations of each undirected edge. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C : Type} [Fintype C]
namespace Network
variable (N : Network V C)

def adjacent (v w : V) := v ≠ w ∧ ∃ c, N.link c v = w ∨ N.link c w = v

def neighbors (v : V) :=
  ((univ.image fun c => N.link c v) ∪ (univ.image fun c => (N.link c).symm v)).erase v

lemma mem_neighbors {v w : V} : w ∈ N.neighbors v ↔ N.adjacent v w := by
  simp only [neighbors,mem_erase,mem_union,mem_image,mem_univ,true_and,adjacent]
  constructor
  · rintro ⟨h,⟨c,hc⟩|⟨c,hc⟩⟩
    · exact ⟨Ne.symm h,c,.inl hc⟩
    · exact ⟨Ne.symm h,c,.inr ((N.link c).symm_apply_eq.mp hc).symm⟩
  · rintro ⟨h,c,hc|hc⟩
    · exact ⟨Ne.symm h,.inl ⟨c,hc⟩⟩
    · exact ⟨Ne.symm h,.inr ⟨c,(N.link c).symm_apply_eq.mpr hc.symm⟩⟩

lemma degree (v : V) : (N.neighbors v).card ≤ 2 * Fintype.card C := by
  refine le_trans (card_le_card (erase_subset _ _)) ?_
  rw [two_mul]
  exact le_trans (card_union_le _ _) (Nat.add_le_add
    (card_image_le.trans (card_univ.le)) (card_image_le.trans (card_univ.le)))

def load (P : Type) [Fintype P] (v w : V) :=
  ((univ.filter (fun c => N.link c v = w)).card +
    (univ.filter (fun c => N.link c w = v)).card) * Fintype.card P

lemma shared (P : Type) [Fintype P] (v w : V) :
    N.load P v w ≤ 2 * Fintype.card C * Fintype.card P := by
  rw [two_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    ((card_filter_le _ _).trans card_univ.le) ((card_filter_le _ _).trans card_univ.le))

end Network
end ShiftNet

#print axioms ShiftNet.Network.adjacent
#print axioms ShiftNet.Network.neighbors
#print axioms ShiftNet.Network.mem_neighbors
#print axioms ShiftNet.Network.degree
#print axioms ShiftNet.Network.load
#print axioms ShiftNet.Network.shared
