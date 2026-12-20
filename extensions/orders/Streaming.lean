import Pipeline

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
variable {V C P : Type} [Fintype V] [Fintype C] [Fintype P] {N : Network V C}
variable {m : Send V ℤ C P} {q r : ℕ}

open Real Filter
variable {n : ℕ} {M : Network (Fin n) Bool} {a L : ℝ}

/-- One code, one positive period per exchange, any fixed number of sequential calls.
One call sends one symbol per ordered pair. Two calls send n symbols per matched input. -/
def Streaming (M : Network (Fin n) Bool) (a L : ℝ) :=
  ∃ (P : Type) (_ : Fintype P) (m : Send (Fin n) ℤ Bool P) (S : Schedule M m) (q : ℕ),
    0 < q ∧ (q:ℝ) ≤ 1 + L*n*(log n)^a ∧
    (∀ (R : Type) [AddCommGroup R] (x : Fin n → Fin n → R) i j,
      S.exchange x j i = x i j) ∧
    (∀ (R : Type) [AddCommGroup R] (perm : Equiv.Perm (Fin n)) (x : Fin n → Fin n → R) i j,
      S.exchange (S.scatter perm x) (perm i) j = x i j) ∧
    (∀ i j, (M.load P i j:ℝ) ≤ L*n*(log n)^a) ∧
    (∀ i j, (M.load (P ⊕ P) i j:ℝ) ≤ 2*L*n*(log n)^a) ∧
    TrafficUsing S a L ∧
    ∀ r : ℕ, 0 < r → TimingLimit S r q

theorem streaming (g : Shape M) (p : Advantage M a L) (hL : 0 < L) (hn : 1 ≤ n) : Streaming M a L := by
  obtain ⟨P,pf,m,S,x,y,cap,load⟩ := every p
  let B := L*n*(log n)^a
  have l : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hb : 0 ≤ B := by unfold B; positivity
  have hq : 0 < ⌊B⌋₊+1 := Nat.succ_pos _
  refine ⟨P,pf,m,S,⌊B⌋₊+1,hq,?_,x,y,cap,load,
    on_schedule S hn (convert_schedule hn g p) load,fun _ hr => deliver S ?_ hq hr⟩
  · rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_right (Nat.floor_le hb) _
  intro v w
  exact Nat.le_succ_of_le (Nat.le_floor (cap v w))

theorem enhanced (ha : 0 ≤ a) (b : Fast two a) (t : Fast three a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ M : Network (Fin n) Bool,
      Shape M ∧ Advantage M a L ∧ EveryDemand M a L ∧ NearPerfect M ∧ Upper M a L ∧
      Streaming M a L := by
  obtain ⟨L,hL,u⟩ := all_sizes ha b t
  refine ⟨L,hL,?_⟩
  filter_upwards [u,eventually_ge_atTop 1] with n h hn
  obtain ⟨M,g,p,d,w⟩ := h
  exact ⟨M,g,p,d,w,convert_schedule hn g p,streaming g p hL hn⟩

end ShiftNet.Orders

#print axioms ShiftNet.Orders.Streaming
#print axioms ShiftNet.Orders.streaming
#print axioms ShiftNet.Orders.enhanced
