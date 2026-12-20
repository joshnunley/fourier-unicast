import Complete
import Streaming

open Filter
namespace ShiftNet.Orders

/-- All sufficiently large orders, all rational balanced demands, and a periodic
execution on unit-capacity undirected links, on the same network. -/
theorem delivery_theorem {a : ℝ} (ha : 1/2 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ M : Network (Fin n) Bool,
      Shape M ∧ Advantage M a L ∧ EveryDemand M a L ∧ NearPerfect M ∧ Upper M a L ∧
      Streaming M a L :=
  enhanced (by linarith) (fast_two ha) (fast_three ha)

end ShiftNet.Orders

#print axioms ShiftNet.Orders.delivery_theorem
