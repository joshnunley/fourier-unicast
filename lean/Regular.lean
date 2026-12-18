import Cubic
import Simulation
import Schedule
import Reduction

/-! A single integer schedule on a simple cubic bipartite graph. Every position on every cycle is itself a terminal. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {n w m : ℕ}

abbrev Population (n : ℕ) := Expanded (Fin n) Combined

lemma combined_size : Fintype.card Combined = 10 := by simp [Combined,Panel,Port]

lemma population_size : Fintype.card (Population n) = 20*n := by
  simp [Population,Expanded,Plug]
  ring

def Regular (n w : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (N : Network (Population n) Bool)
    (a : Send (Population n) ℤ Bool P),
    Nonempty (Schedule N a) ∧
    (∀ v, (N.neighbors v).card = 3) ∧
    (∀ v u, N.adjacent v u → v.2.2 ≠ u.2.2) ∧
    (∀ v u, N.load P v u ≤ 64080 * (20*n) * w) ∧
    ∀ r : ℕ, 2 * 5^r ≤ 20*n → ∀ cap : ℝ, N.Routing cap →
      (20 * (n:ℝ)) * r ≤ 8 * cap

theorem regularize (u : Universal n w) (hw : 1 ≤ w) : Regular n w := by
  obtain ⟨P,_,N,a,hp,h,_⟩ := u
  have count : Fintype.card (Cluster.Copies (Fin n) Combined P) ≤ 320400 * n * w := by
    simp [Cluster.Copies,Plug,Combined,Panel,Port]
    have ub := Nat.mul_le_mul_left n hw
    nlinarith only [hp,ub]
  refine ⟨Cluster.Copies (Fin n) Combined P,inferInstance,Cluster.graph N,
    Cluster.tape N a,schedule (Cluster.expand N a h),
    Cluster.regular N (by rw [combined_size]; decide),fun _ _ => Cluster.bipartite N,?_,?_⟩
  · intro v u
    refine ((Cluster.graph N).shared _ v u).trans ?_
    rw [Fintype.card_bool]
    nlinarith only [count]
  · intro r hr c q
    have z := Network.route_lower q (r := r) (by
      rw [population_size,Fintype.card_bool]
      exact hr)
    rw [population_size,Fintype.card_bool] at z
    norm_num at z
    exact z

theorem cubic_reduction (hn : 4*m+6 ≤ n) (b : Budget two n m) (t : Budget three n m) :
    Regular n (6*m+9) :=
  regularize (reduction hn b t) (by omega)

end ShiftNet

#print axioms ShiftNet.combined_size
#print axioms ShiftNet.population_size
#print axioms ShiftNet.Regular
#print axioms ShiftNet.regularize
#print axioms ShiftNet.cubic_reduction
