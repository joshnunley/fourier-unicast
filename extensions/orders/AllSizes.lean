import Disjoint

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

open Real Filter
variable {n w : ℕ} {a D : ℝ}


def EveryDemand (M : Network (Fin n) Bool) (a L : ℝ) :=
  ∃ (P : Type) (_ : Fintype P) (m : Send (Fin n) ℤ Bool P) (S : Schedule M m),
    (∀ (A : Type) [AddCommGroup A] (x : Fin n → Fin n → A) i j,
      S.exchange x j i = x i j) ∧
    (∀ (A : Type) [AddCommGroup A] (perm : Equiv.Perm (Fin n)) (x : Fin n → Fin n → A) i j,
      S.exchange (S.scatter perm x) (perm i) j = x i j) ∧
    (∀ v u, (M.load P v u:ℝ) ≤ L*n*(log n)^a) ∧
    (∀ v u, (M.load (P ⊕ P) v u:ℝ) ≤ 2*L*n*(log n)^a)

def NearPerfect (M : Network (Fin n) Bool) :=
  ∃ (s : Pairing n) (perm : Equiv.Perm (Fin n)),
    (∀ i, perm (s (i,false)) = s (i,true)) ∧
    ∀ c : ℝ, M.Sessions (fun i => s (i,false)) (fun i => s (i,true)) c →
      log (n:ℝ) ≤ 2952*c

theorem every {M : Network (Fin n) Bool} (h : Advantage M a D) : EveryDemand M a D := by
  obtain ⟨⟨P,pf,m,⟨S⟩,hl⟩,_⟩ := h
  simp only [Fintype.card_fin] at hl
  refine ⟨P,pf,m,S,fun _ _ _ _ _ => S.exchange_eq _ _ _,fun _ _ _ _ _ _ => S.permute _ _ _ _,
    hl,?_⟩
  intro v u
  rw [M.twice]
  push_cast
  linarith [hl v u]

def ExactOrderTheorem (a : ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ M : Network (Fin n) Bool,
    Shape M ∧ Advantage M a L ∧ EveryDemand M a L ∧ NearPerfect M

theorem all_sizes (ha : 0 ≤ a) (b : Fast two a) (t : Fast three a) : ExactOrderTheorem a := by
  obtain ⟨L,hL,z⟩ := exact_orders ha b t
  refine ⟨L,hL,?_⟩
  filter_upwards [z,eventually_ge_atTop 84] with n h hn
  obtain ⟨M,g,u⟩ := h
  exact ⟨M,g,u,every u,hard_pairs M hn⟩

end ShiftNet.Orders

#print axioms ShiftNet.Orders.EveryDemand
#print axioms ShiftNet.Orders.NearPerfect
#print axioms ShiftNet.Orders.every
#print axioms ShiftNet.Orders.ExactOrderTheorem
#print axioms ShiftNet.Orders.all_sizes
