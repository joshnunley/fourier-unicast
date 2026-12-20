import Cover

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


variable (A : Cover N Y L)

theorem Cover.degree (y : Y) : (A.graph.neighbors y).card ≤ 3 := by
  have h : A.graph.neighbors y ⊆ {A.ring.next y,A.ring.next.symm y,A.mate y} := by
    intro z hz
    rw [Network.mem_neighbors] at hz
    rw [mem_insert,mem_insert,mem_singleton]
    obtain ⟨_,(_|_),g|g⟩ := hz
    · exact .inl g.symm
    · exact .inr (.inl (A.ring.next.eq_symm_apply.mpr g))
    · exact .inr (.inr g.symm)
    · exact .inr (.inr (by rw [← show A.mate z = y from g,A.invol]))
  have u := card_le_card h
  have v := card_insert_le (A.ring.next y) {A.ring.next.symm y,A.mate y}
  have w := card_insert_le (A.ring.next.symm y) {A.mate y}
  rw [card_singleton] at w
  omega

theorem Cover.three (y : Y) (z : Y → Bool)
    (flip : ∀ b t, z (A.graph.link b t) = !z t)
    (h : A.ring.next y ≠ A.ring.next.symm y)
    (g : A.mate y ≠ A.ring.next y) (a : A.mate y ≠ A.ring.next.symm y) :
    (A.graph.neighbors y).card = 3 := by
  have diff (b : Bool) (v : Y) : A.graph.link b v ≠ v := by
    intro he
    have u := flip b v
    rw [he] at u
    cases e : z v <;> rw [e] at u <;> contradiction
  have sub : {A.mate y,A.ring.next y,A.ring.next.symm y} ⊆ A.graph.neighbors y := by
    intro u hu
    rw [Network.mem_neighbors]
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact ⟨(diff true y).symm,true,.inl rfl⟩
    · exact ⟨(diff false y).symm,false,.inl rfl⟩
    have eq : A.graph.link false (A.ring.next.symm y) = y := A.ring.next.apply_symm_apply _
    exact ⟨ne_of_eq_of_ne eq.symm (diff false _),false,.inr eq⟩
  have hk := card_le_card sub
  rw [card_insert_of_notMem (by simp [g,a]),card_insert_of_notMem (by simp [h]),card_singleton] at hk
  exact le_antisymm (A.degree _) hk

end ShiftNet.Orders

#print axioms ShiftNet.Orders.Cover.degree
#print axioms ShiftNet.Orders.Cover.three
