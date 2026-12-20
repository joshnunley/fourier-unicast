import Ports
import Odd
import Relabel

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


def Shape {n : ℕ} (M : Network (Fin n) Bool) : Prop :=
  (∀ x, (M.neighbors x).card ≤ 3) ∧ (2 ∣ n → (∀ x, (M.neighbors x).card = 3) ∧
    ∃ color : Fin n → Bool, ∀ x y, M.adjacent x y → color x ≠ color y)

theorem fit {n : ℕ} (big : 20 ≤ n) (N : Network (Fin (n/20)) Combined) :
    ∃ (T : Type) (_ : Fintype T) (A : Cover N (Fin n) T),
      Fintype.card T ≤ 39 ∧ Shape A.graph := by
  let v : Fin (n/20) := ⟨0,by omega⟩
  let t : Nonempty Combined := Fintype.card_pos_iff.mp (by rw [combined_size]; decide)
  let c : Combined := Classical.choice t
  let r := n % 20 / 2
  let Y := Even (Fin (n/20)) Combined r
  let L := Seats Combined r
  let A : Cover N Y L := evenCover v c N r
  have cy : Fintype.card Y = ((n/20)*10 + r)*2 := by
    simp [Y,Even,Port,Combined,Panel,ShiftNet.Port]
  have cl : Fintype.card L ≤ 38 := by
    simp [L,Seats,Combined,Panel,ShiftNet.Port]
    omega
  by_cases hn : 2 ∣ n
  · let e : Y ≃ Fin n := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    refine ⟨L,inferInstance,rename A e,by omega,(rename A e).degree,fun _ => ⟨?_,?_⟩⟩
    · intro x
      obtain ⟨z,rfl⟩ := e.surjective x
      rw [rename_size]
      exact cubic v c N (by rw [combined_size]; decide) z
    refine ⟨fun x => (e.symm x).2,?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    simp only [rename_adj,e.symm_apply_apply]
    exact colors v c N
  let e : Option Y ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_option]; omega)
  let B := rename (oddCover A v (Sum.inl c,false)) e
  refine ⟨Option L,inferInstance,B,?_,B.degree,fun h => (hn h).elim⟩
  rw [Fintype.card_option]
  omega

end ShiftNet.Orders

#print axioms ShiftNet.Orders.Shape
#print axioms ShiftNet.Orders.fit
