import Delivery
import Capacity
import Placement
import Transform

/-! A finite comparison, uniform in the field, circuit sizes and placement of the gates. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {K V P : Type} [CommRing K] [Fintype V] [Fintype P]

/-- The same undirected simple graph has a causal code at budget L,
and a lower bound on every fractional routing at uniform edge capacity. -/
def Comparison (N : Network V Port) (m : Send V K Port P) (L : ℕ) : Prop :=
  AllPairs N m ∧
  (∀ v, (N.neighbors v).card ≤ 8) ∧
  (∀ v w, N.load P v w ≤ L) ∧
  ∀ (r : ℕ), 2 * 9^r ≤ Fintype.card V → ∀ (c : ℝ), N.Routing c →
    (Fintype.card V:ℝ) * r ≤ 16 * c

variable {G R F A B : Type} [AddCommGroup G] [Fintype G] [Fintype R]

theorem Machine.compare (M : Machine G R K) :
    Comparison M.net M.messages (32 * Fintype.card (Node G R) * Fintype.card R) := by
  refine ⟨M.all_pairs,fun v => ?_,fun v w => ?_,fun r hr c q => ?_⟩
  · simpa [Port] using M.net.degree v
  · refine (M.net.shared (Packet G R) v w).trans (le_of_eq ?_)
    simp [Port,Packet,Lane,Node,Cell,Local]
    ring
  · have h := Network.route_lower q (r := r) (by simpa [Port] using hr)
    norm_num [Port] at h ⊢
    exact h

abbrev Physical (G : Type) (k : ℕ) := Node G (Sites (Fin k))
abbrev Messages (G : Type) (k : ℕ) := Packet G (Sites (Fin k))

theorem physical_size (G : Type) [Fintype G] (k : ℕ) :
    Fintype.card (Physical G k) = 2 * Fintype.card G * (k + 2) := by
  simp [Physical,Node,Cell,Sites]
  ring

variable [Fintype F] [Fintype A] [Fintype B]

theorem Stages.compile (S : Stages G F A B K) (k : ℕ)
    (fits : Fintype.card A + Fintype.card F + Fintype.card B ≤ Fintype.card G * k) :
    ∃ (N : Network (Physical G k) Port) (m : Send (Physical G k) K Port (Messages G k)),
      Comparison N m (32 * Fintype.card (Physical G k) * (k + 2)) := by
  have hm : Fintype.card (Work F A B) ≤ Fintype.card (G × Fin k) := by
    simpa [Work,add_assoc] using fits
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hm
  exact ⟨(S.machine e).net,(S.machine e).messages,by
    simpa only [Sites,Fintype.card_option,Fintype.card_fin,Nat.add_assoc] using
      (S.machine e).compare⟩

theorem Transform.compile (T : Transform G F A B K) :
    ∃ k : ℕ, Fintype.card G * (k + 2) ≤
        Fintype.card A + Fintype.card F + Fintype.card B + 3 * Fintype.card G ∧
      ∃ (N : Network (Physical G k) Port) (m : Send (Physical G k) K Port (Messages G k)),
        Comparison N m (32 * Fintype.card (Physical G k) * (k + 2)) := by
  let s := Fintype.card A + Fintype.card F + Fintype.card B
  let n := Fintype.card G
  have hp : 0 < n := Fintype.card_pos
  have d := Nat.div_add_mod s n
  have r := Nat.mod_lt s hp
  refine ⟨s / n + 1,?_,T.stages.compile _ ?_⟩
  · change n * (s / n + 1 + 2) ≤ s + 3 * n
    rw [Nat.mul_add,Nat.mul_add]
    omega
  · change s ≤ n * (s / n + 1)
    rw [Nat.mul_add,Nat.mul_one]
    omega

end ShiftNet

#print axioms ShiftNet.Comparison
#print axioms ShiftNet.Machine.compare
#print axioms ShiftNet.physical_size
#print axioms ShiftNet.Stages.compile
#print axioms ShiftNet.Transform.compile
