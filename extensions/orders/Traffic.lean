import Serve

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
open ShiftNet.Mixing

variable {V : Type} [Fintype V]

open Real
variable {n : ℕ} {M : Network (Fin n) Bool} {a L : ℝ}

/-- The same schedule and the same packet counts work for all abelian alphabets.
The last clause also provides a causal program with a total-cost guarantee. -/
def TrafficUsing {P : Type} [Fintype P] {m : Send (Fin n) ℤ Bool P} (S : Schedule M m) (a L : ℝ) :=
    ∀ (X : Fin n → Fin n → ℚ), Traffic X →
    ∃ (A : Type) (_ : Fintype A) (σ : A → Equiv.Perm (Fin n))
      (D : Fin n → Fin n → ℕ) (f : PairSlots D → A × Fin n × Fin n),
      let B := n * Fintype.card A
      0 < B ∧ (∀ i j, (D i j:ℝ) = B * (X i j:ℝ)) ∧
      Function.Injective f ∧ (∀ z, (f z).2.1 = z.1) ∧ (∀ z, σ (f z).1 (f z).2.1 = z.2.1) ∧
      (∀ (R : Type) [AddCommGroup R] (x : PairSlots D → R) z,
        let y := Function.extend f x (fun _ => 0)
        let u := (f z).1
        S.exchange (S.scatter (σ u) (fun i j => y (u,i,j))) z.2.1 (f z).2.2 = x z) ∧
      (∀ i j, (Fintype.card A:ℝ) * M.load (P ⊕ P) i j ≤ B * (2*L*(log n)^a)) ∧
      ∀ (K : Type) [CommRing K], All K (links M) D ((B:ℝ)*n*(4*L*(log n)^a))

theorem on_schedule {P : Type} [Fintype P] {m : Send (Fin n) ℤ Bool P}
    (S : Schedule M m) (hn : 0 < n) (cap : Upper M a L)
    (load : ∀ i j, (M.load (P ⊕ P) i j:ℝ) ≤ 2*L*n*(log n)^a) :
    TrafficUsing S a L := by
  intro X hX
  obtain ⟨A,af,an,σ,d,e,r⟩ := time_share hX
  let D i j := n * d i j
  have room (i j : Fin n) :=
    Nat.mul_le_mul_left n (r i j)
  obtain ⟨f,hf,hs,ht⟩ := place (σ:=σ) (D:=D) (by rw [Fintype.card_fin]; exact room)
  refine ⟨A,af,σ,D,f,Nat.mul_pos hn Fintype.card_pos,?_,hf,hs,ht,traffic_decode S f hf ht,?_,?_⟩
  · intro i j
    simp only [D,Nat.cast_mul,e,mul_assoc]
  · intro i j
    apply (mul_le_mul_of_nonneg_left (load i j) (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))).trans_eq
    push_cast
    ring
  intro K _
  have z := boxes (σ:=σ) (blocks:=fun _ => n) (k:=n) (D:=D)
    (fun u => (cap.2 K).2 (σ u)) (fun _ => dvd_refl _) room
  rwa [Fintype.card_fin,← Nat.cast_mul] at z

end ShiftNet.Orders

#print axioms ShiftNet.Orders.TrafficUsing
#print axioms ShiftNet.Orders.on_schedule
