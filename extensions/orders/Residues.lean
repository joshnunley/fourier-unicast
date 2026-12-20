import Traffic
import Mathlib.Data.Sym.Sym2

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
variable {V C P : Type} [Fintype V] [Fintype C] [Fintype P] {N : Network V C}
variable {m : Send V ℤ C P} {q r : ℕ}

omit [Fintype V] [Fintype C] [Fintype P] in
def edge (N : Network V C) (e : Event V C P) : Sym2 V := s(e.2.1,N.link e.1 e.2.1)

theorem directed (N : Network V C) (u v : V) :
    (univ.filter (fun e : Event V C P => e.2.1 = u ∧ N.link e.1 e.2.1 = v)).card =
      (univ.filter (fun c => N.link c u = v)).card * Fintype.card P := by
  rw [← Nat.cast_id (univ.filter (fun e : Event V C P => e.2.1 = u ∧ N.link e.1 e.2.1 = v)).card,← sum_boole,Fintype.sum_prod_type]
  rw [← Nat.cast_id (univ.filter (fun c => N.link c u = v)).card,← sum_boole,sum_mul]
  refine sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type,sum_eq_single u]
  · by_cases eq : N.link c u = v <;> simp [eq]
  · intro w _ h
    simp [h]
  simp

theorem edge_count (N : Network V C) (u v : V) :
    Fintype.card {e : Event V C P // edge N e = s(u,v)} ≤ N.load P u v := by
  rw [Fintype.card_subtype]
  simp only [edge,Sym2.eq_iff,filter_or]
  apply (card_union_le _ _).trans
  rw [directed,directed,Network.load,add_mul]

/-- Different tape entries on an undirected edge get distinct time residues. -/
theorem residues (h : ∀ u v, N.load P u v ≤ q) :
    ∃ f : Event V C P → Fin q, ∀ e a, edge N e = edge N a → f e = f a → e = a := by
  have k (b : Sym2 V) : Fintype.card {e : Event V C P // edge N e = b} ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin]
    exact Sym2.inductionOn b (fun u v => (edge_count N u v).trans (h u v))
  let g := fun b => Classical.choice (Function.Embedding.nonempty_of_card_le (k b))
  let f (e : Event V C P) := g (edge N e) ⟨e,rfl⟩
  have eq (e : Event V C P) (b : Sym2 V) (he : edge N e = b) :
      f e = g b ⟨e,he⟩ := by subst b; rfl
  refine ⟨f,?_⟩
  intro e a h₁ h₂
  rw [eq e _ h₁,eq a _ rfl] at h₂
  exact congrArg Subtype.val ((g _).injective h₂)

end ShiftNet.Orders

#print axioms ShiftNet.Orders.directed
#print axioms ShiftNet.Orders.edge_count
#print axioms ShiftNet.Orders.residues
