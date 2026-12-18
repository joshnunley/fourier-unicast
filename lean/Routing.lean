import Balls

/-! Fractional routing of one field symbol per ordered pair. Capacity is shared by the two directions. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Network
variable {V C : Type} [Fintype V] [Fintype C] {N : Network V C} {cap : ℝ}

structure Routing (N : Network V C) (cap : ℝ) where
  nonnegative : 0 ≤ cap
  flow : V → V → V → V → ℝ
  positive : ∀ a b i j, 0 ≤ flow a b i j
  support : ∀ a b i j, ¬N.adjacent i j → flow a b i j = 0
  budget : ∀ i j, (∑ a, ∑ b, (flow a b i j + flow a b j i)) ≤ cap
  balance : ∀ a b i,
    (∑ j, flow a b j i) - (∑ j, flow a b i j) =
      (if i = b then 1 else 0) - (if i = a then 1 else 0)

namespace Routing
variable (q : N.Routing cap)

omit [Fintype C] in
lemma potential (a b : V) (p : V → ℝ) :
    p b - p a = ∑ i, ∑ j, q.flow a b i j * (p j - p i) := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => congrArg (fun x => x * p i) (q.balance a b i)
  simp only [sub_mul,sum_sub_distrib,sum_mul,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    if_true] at h
  simp only [mul_sub,sum_sub_distrib]
  rw [← h,sum_comm (f := fun i j => q.flow a b j i * p i)]

lemma per_pair (a b : V) (r : ℕ) :
    N.height a r b ≤ ∑ i, ∑ j, q.flow a b i j := by
  have h := q.potential a b (N.height a r)
  rw [N.at_start,sub_zero] at h
  rw [h]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases adj : N.adjacent i j
  · exact mul_le_of_le_one_right (q.positive _ _ _ _) (N.step a r adj)
  · rw [q.support _ _ _ _ adj,zero_mul]

lemma per_vertex (i : V) :
    (∑ j, ∑ a, ∑ b, q.flow a b i j) ≤ (2 * Fintype.card C) * cap := by
  have h (j : V) (_ : j ∈ univ) :
      (∑ a, ∑ b, q.flow a b i j) ≤ if j ∈ N.neighbors i then cap else 0 := by
    split
    · refine le_trans ?_ (q.budget i j)
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_add_of_nonneg_right (q.positive _ _ _ _)
    · rename_i h'
      rw [N.mem_neighbors] at h'
      simp [q.support _ _ _ _ h']
  have hh := sum_le_sum h
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ q.nonnegative)
  exact_mod_cast N.degree i

end Routing
end Network
end ShiftNet

#print axioms ShiftNet.Network.Routing
#print axioms ShiftNet.Network.Routing.potential
#print axioms ShiftNet.Network.Routing.per_pair
#print axioms ShiftNet.Network.Routing.per_vertex
