import Unify
import Main

open Filter
namespace ShiftNet.Orders

/-- One network and one integer code for each sufficiently large order.
On even orders the graph is cubic and bipartite. -/
theorem all_orders {a : ℝ} (ha : 1/2 < a) : ExactOrderTheorem a :=
  all_sizes (by linarith) (fast_two ha) (fast_three ha)

theorem unified_upper {a : ℝ} (ha : 1/2 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ M : Network (Fin n) Bool,
      Shape M ∧ Advantage M a L ∧ EveryDemand M a L ∧ NearPerfect M ∧ Upper M a L := by
  obtain ⟨L,hL,z⟩ := all_orders ha
  refine ⟨L,hL,?_⟩
  filter_upwards [z,eventually_ge_atTop 1] with n h hn
  obtain ⟨M,g,u,v,w⟩ := h
  exact ⟨M,g,u,v,w,convert_schedule hn g u⟩

end ShiftNet.Orders

#print axioms ShiftNet.Orders.all_orders
#print axioms ShiftNet.Orders.unified_upper
