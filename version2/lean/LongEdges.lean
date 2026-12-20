import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Subdivision of an arbitrary simple cubic graph, with one leaf at each
old vertex's chosen port. The order on the vertices orients each edge once. -/
noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long

structure Base (n : ℕ) where
  adj : Fin n → Fin n → Prop
  rev : ∀ {x y}, adj x y → adj y x
  ne : ∀ {x y}, adj x y → x ≠ y
  degree : ∀ x, (univ.filter (adj x)).card = 3

namespace Base
variable {n : ℕ} (g : Base n)

def pick (x : Fin n) : Fin n :=
  (show (univ.filter (g.adj x)).Nonempty from card_pos.mp (by rw [g.degree]; decide)).choose

theorem chosen (x : Fin n) : g.adj x (g.pick x) :=
  (mem_filter.mp (show (univ.filter (g.adj x)).Nonempty from
    card_pos.mp (by rw [g.degree]; decide)).choose_spec).2

abbrev Edge := {p : Fin n × Fin n // g.adj p.1 p.2 ∧ p.1 < p.2}

def rail {x y : Fin n} (h : g.adj x y) : g.Edge :=
  if l : x < y then ⟨(x,y),h,l⟩ else ⟨(y,x),g.rev h,lt_of_le_of_ne (le_of_not_gt l) (g.ne h).symm⟩

theorem rail_ends {x y : Fin n} (h : g.adj x y) :
    (g.rail h).val = (x,y) ∨ (g.rail h).val = (y,x) := by
  unfold rail
  split <;> simp

theorem rail_rev {x y : Fin n} (h : g.adj x y) :
    g.rail (g.rev h) = g.rail h := by
  have hn := g.ne h
  unfold rail
  split <;> split <;> first | rfl | omega

theorem rail_of (e : g.Edge) : g.rail e.property.1 = e := by
  rw [rail,dite_eq_left e.property.2]

theorem rail_pair {x y : Fin n} (h : g.adj x y) :
    s((g.rail h).val.1,(g.rail h).val.2) = s(x,y) := by
  rcases g.rail_ends h with a|a <;> simp [a]

theorem num_edges : 2 * Fintype.card g.Edge = 3*n := by
  let D := {p : Fin n × Fin n // g.adj p.1 p.2}
  let pair (a : g.Edge × Bool) : D := if a.2 then
    ⟨(a.1.val.2,a.1.val.1),g.rev a.1.property.1⟩ else ⟨a.1.val,a.1.property.1⟩
  let back (d : D) : g.Edge × Bool := (g.rail d.property,decide (d.val.2 < d.val.1))
  have p : Function.LeftInverse back pair := by
    rintro ⟨e,b⟩
    cases b <;> simp [back,pair,g.rail_of,e.property.2,not_lt.mpr e.property.2.le]
    exact (g.rail_rev e.property.1).trans (g.rail_of e)
  have q : Function.RightInverse back pair := by
    rintro ⟨⟨x,y⟩,h⟩
    have hn : x ≠ y := g.ne h
    by_cases l : x < y
    · simp [back,pair,rail,l,not_lt.mpr l.le]
    · have r : y < x := by omega
      simp [back,pair,rail,l,r]
  have c := Fintype.card_congr (Equiv.ofBijective pair ⟨p.injective,q.surjective⟩)
  have z : Fintype.card D = 3*n := by
    unfold D
    rw [Fintype.card_subtype,← Nat.cast_id (filter _ _).card,← sum_boole,
      Fintype.sum_prod_type]
    simp [sum_boole,g.degree,Nat.mul_comm]
  rw [Fintype.card_prod,Fintype.card_bool,z,mul_comm] at c
  exact c

end Base
end ShiftNet.Long

#print axioms ShiftNet.Long.Base.num_edges
