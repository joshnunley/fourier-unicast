import LongCut
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long

variable {X I : Type} [Fintype X] [Fintype I]

structure Flow (G : X → X → Prop) (s t : I → X) (c : ℝ) where
  nonnegative : 0 ≤ c
  flow : I → X → X → ℝ
  positive : ∀ a i j, 0 ≤ flow a i j
  support : ∀ a i j, ¬G i j → flow a i j = 0
  budget : ∀ i j, (∑ a, (flow a i j + flow a j i)) ≤ c
  balance : ∀ a i,
    (∑ j, flow a j i) - (∑ j, flow a i j) =
      (if i = t a then 1 else 0) - (if i = s a then 1 else 0)

namespace Base
variable {n : ℕ} (g : Base n) (k : ℕ)
variable {s t : I → Fin n} {c : ℝ}

def tip (x : Fin n) : g.Node k := .inl (x,true)

variable (q : Flow (g.link k) (g.tip k ∘ s) (g.tip k ∘ t) c)

def total (a : I) (x y : Fin n) :=
  ∑ u, ∑ v, if g.owner k u = x ∧ g.owner k v = y then q.flow a u v else 0

def push (a : I) (x y : Fin n) := if x = y then (0:ℝ) else g.total k q a x y

theorem sum_balance (a : I) (x : Fin n) :
    (∑ y, g.total k q a y x) - (∑ y, g.total k q a x y) =
    (if x = t a then 1 else 0) - (if x = s a then 1 else 0) := by
  have left : (∑ y, g.total k q a y x) =
      ∑ v, if g.owner k v = x then ∑ u, q.flow a u v else 0 := by
    unfold total
    rw [sum_comm]
    have expand (v : g.Node k) :
        (if g.owner k v = x then ∑ u, q.flow a u v else 0) =
          ∑ u, if g.owner k v = x then q.flow a u v else 0 := by
      by_cases h : g.owner k v = x <;> simp [h]
    simp_rw [expand]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : g.owner k v = x <;> simp [h]
  have right : (∑ y, g.total k q a x y) =
      ∑ u, if g.owner k u = x then ∑ v, q.flow a u v else 0 := by
    unfold total
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    by_cases h : g.owner k u = x <;> simp [h]
  rw [left,right,← sum_sub_distrib]
  have eq (u) : ((if g.owner k u = x then ∑ v, q.flow a v u else 0) -
          (if g.owner k u = x then ∑ v, q.flow a u v else 0)) =
      (if u = (g.tip k ∘ t) a then (if g.owner k u = x then (1:ℝ) else 0) else 0) -
      (if u = (g.tip k ∘ s) a then (if g.owner k u = x then (1:ℝ) else 0) else 0) := by
    by_cases h : g.owner k u = x
    · simp only [h,ite_true]
      rw [q.balance]
      split <;> split <;> simp_all only
    simp [h]
  simp_rw [eq]
  simp [sum_sub_distrib,tip,owner,eq_comm]

theorem push_balance (a : I) (x : Fin n) :
    (∑ y, g.push k q a y x) - (∑ y, g.push k q a x y) =
    (if x = t a then 1 else 0) - (if x = s a then 1 else 0) := by
  rw [← g.sum_balance k q a x,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;> simp [push,h,Ne.symm]

theorem push_support (hk : 0 < k) (a : I) (x y : Fin n) (bad : ¬g.adj x y) :
    g.push k q a x y = 0 := by
  unfold push
  split
  · rfl
  next ne =>
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    split
    next h =>
      rcases h with ⟨rfl,rfl⟩
      apply q.support
      intro l
      exact bad (g.cross k hk l ne).choose
    rfl

theorem push_le (hk : 0 < k) (a : I) {x y} (h : g.adj x y) :
    g.push k q a x y ≤ q.flow a (g.gate k h) (g.gate k (g.rev h)) := by
  rw [push,ite_eq_right (g.ne h),total]
  have vanish (u v : g.Node k) (neq : u ≠ g.gate k h ∨ v ≠ g.gate k (g.rev h)) :
      (if g.owner k u = x ∧ g.owner k v = y then q.flow a u v else 0) = 0 := by
    split
    next guard =>
      rcases guard with ⟨rfl,rfl⟩
      apply q.support
      intro l
      obtain ⟨_,a,b⟩ := g.cross k hk l (g.ne h)
      exact neq.elim (· a) (· b)
    rfl
  rw [sum_eq_single (g.gate k h) (fun u _ d => sum_eq_zero fun v _ =>
    vanish u v (.inl d)) (by simp)]
  rw [sum_eq_single (g.gate k (g.rev h)) (fun v _ d => vanish _ v (.inr d)) (by simp)]
  split
  · exact le_rfl
  exact q.positive _ _ _

def contract (hk : 0 < k) : Flow g.adj s t c where
  nonnegative := q.nonnegative
  flow := g.push k q
  positive := by
    intro a x y
    unfold push total
    split
    · exact le_rfl
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    split
    · exact q.positive _ _ _
    exact le_rfl
  support := g.push_support k q hk
  budget := by
    intro x y
    by_cases h : g.adj x y
    · exact le_trans (sum_le_sum fun a _ =>
        add_le_add (g.push_le k q hk a h) (g.push_le k q hk a (g.rev h))) (q.budget _ _)
    have h' : ¬ g.adj y x := fun h' => h (g.rev h')
    simpa [fun a => g.push_support k q hk a x y h,
      fun a => g.push_support k q hk a y x h'] using q.nonnegative
  balance := by
    intro a i
    rw [g.push_balance k q]
    split <;> split <;> simp_all only

end Base
end ShiftNet.Long
#print axioms ShiftNet.Long.Base.contract
