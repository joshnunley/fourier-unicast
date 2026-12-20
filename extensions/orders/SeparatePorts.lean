import Spin

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

variable {A : Type} (f : A → V) (r : Rings f) (π : Equiv.Perm A)


def Plenty (f : A → V) := ∀ v, ∃ S : Finset A, 3 ≤ S.card ∧ ∀ x ∈ S, f x = v

theorem no_short (h : Plenty f) (a : A) :
    r.next (r.next a) ≠ a ∧ r.next a ≠ a := by
  have hn : r.next (r.next a) ≠ a := by
    intro he
    obtain ⟨S,hS,hs⟩ := h (f a)
    have sub : S ⊆ {a,r.next a} := by
      intro x hx
      apply r.reach (fun t => t ∈ ({a,r.next a} : Finset A)) _ a x (hs x hx).symm (by simp)
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp [he]
    have u := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at u
    omega
  exact ⟨hn,fun e => hn (by rw [e,e])⟩

theorem distinct (h : Plenty f) (loc : ∀ a, f (π a) = f a → π a = a) (x : A × Bool) :
    spin f r x ≠ (spin f r).symm x ∧ step f r π x ≠ spin f r x ∧
      step f r π x ≠ (spin f r).symm x := by
  have h1 (a : A) : r.next (π a) ≠ a := by
    intro he
    have eq := loc a (by rw [← r.same (π a),he])
    rw [eq] at he
    exact (no_short f r h a).2 he
  have h2 (a : A) : r.next (r.next (π a)) ≠ a := by
    intro he
    have eq := loc a (by rw [← r.same (π a),← r.same (r.next (π a)),he])
    rw [eq] at he
    exact (no_short f r h a).1 he
  rcases x with ⟨a,_|_⟩
  · refine ⟨fun e => (no_short f r h a).2 (r.next.eq_symm_apply.mp (Prod.mk.inj e).1),
      fun e => h1 a (Prod.mk.inj e).1,
      fun e => h2 a (r.next.eq_symm_apply.mp (Prod.mk.inj e).1)⟩
  have s (b : A) (e : π.symm (r.next.symm a) = b) : r.next (π b) = a := by
    rw [← e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨fun e => (no_short f r h a).2 (Prod.mk.inj e).1,
    fun e => h2 (r.next a) ?_,fun e => h1 a (s _ (Prod.mk.inj e).1)⟩
  rw [s _ (Prod.mk.inj e).1]

end ShiftNet.Orders

#print axioms ShiftNet.Orders.no_short
#print axioms ShiftNet.Orders.distinct
