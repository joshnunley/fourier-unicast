import Separate

/-! Real fractional flows for a list of directed unit demands, with a shared undirected edge budget. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
namespace Network
variable {V I : Type} [Fintype V] [Fintype I] {N : Network V Bool} {c : ℝ} {s t : I → V}

structure Sessions (N : Network V Bool) (s t : I → V) (c : ℝ) where
  nonnegative : 0 ≤ c
  flow : I → V → V → ℝ
  positive : ∀ a i j, 0 ≤ flow a i j
  support : ∀ a i j, ¬N.adjacent i j → flow a i j = 0
  budget : ∀ i j, (∑ a, (flow a i j + flow a j i)) ≤ c
  balance : ∀ a i,
    (∑ j, flow a j i) - (∑ j, flow a i j) =
      (if i = t a then 1 else 0) - (if i = s a then 1 else 0)

namespace Sessions
variable (q : N.Sessions s t c)

lemma potential (a : I) (p : V → ℝ) :
    p (t a) - p (s a) = ∑ i, ∑ j, q.flow a i j * (p j - p i) := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => congrArg (fun x => x * p i) (q.balance a i)
  simp only [sub_mul,sum_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,
    if_true] at h
  simp only [mul_sub,sum_sub_distrib]
  rw [← h,sum_comm (f := fun i j => q.flow a j i * p i)]

lemma per_session (a : I) (r : ℕ) :
    N.height (s a) r (t a) ≤ ∑ i, ∑ j, q.flow a i j := by
  have h := q.potential a (N.height (s a) r)
  rw [N.at_start,sub_zero] at h
  rw [h]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases adj : N.adjacent i j
  · exact mul_le_of_le_one_right (q.positive _ _ _) (N.step (s a) r adj)
  · rw [q.support _ _ _ adj,zero_mul]

lemma budget_at (i : V) : (∑ a, ∑ j, q.flow a i j) ≤ 4*c := by
  have h (j : V) (_ : j ∈ univ) :
      (∑ a, q.flow a i j) ≤ if j ∈ N.neighbors i then c else 0 := by
    split
    · exact le_trans (sum_le_sum fun a _ =>
        le_add_of_nonneg_right (q.positive a j i)) (q.budget i j)
    · rename_i h'
      rw [N.mem_neighbors] at h'
      simp [q.support _ _ _ h']
  have hh := sum_le_sum h
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,sum_comm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ q.nonnegative)
  have u := N.degree i
  rw [Fintype.card_bool] at u
  exact_mod_cast u

include q in
theorem cost (r : ℕ) :
    (∑ a, N.height (s a) r (t a)) ≤ Fintype.card V * (4*c) := by
  have h := sum_le_sum (s := univ) fun i _ => q.budget_at i
  rw [sum_const,nsmul_eq_mul,card_univ,sum_comm] at h
  exact le_trans (sum_le_sum fun i _ => q.per_session i r) h

end Sessions

theorem matching_lower {k r : ℕ} (N : Network V Bool) (s : Fin k → V) (t : Fin k ↪ V)
    (size : Fintype.card V = 2*k) (big : 2*5^r ≤ k) :
    ∃ π : Equiv.Perm (Fin k), ∀ c : ℝ, N.Sessions s (fun i => t (π i)) c →
      (r:ℝ) ≤ 16*c := by
  obtain ⟨π,hπ⟩ := N.separated s t big
  refine ⟨π,fun c q => ?_⟩
  have h := q.cost r
  rw [size] at h
  push_cast at h
  have hp : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) big : 0 < k)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h,hπ]

end Network
end ShiftNet

#print axioms ShiftNet.Network.Sessions
#print axioms ShiftNet.Network.Sessions.potential
#print axioms ShiftNet.Network.Sessions.per_session
#print axioms ShiftNet.Network.Sessions.budget_at
#print axioms ShiftNet.Network.Sessions.cost
#print axioms ShiftNet.Network.matching_lower
