import Sharing

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
open ShiftNet.Mixing

variable {V : Type} [Fintype V]

variable {A : Type} [Fintype A] {σ : A → Equiv.Perm V} {D : V → V → ℕ}

/-- Place each requested symbol into one lane of one permutation schedule. -/
theorem place (room : ∀ i j, D i j ≤ Fintype.card V * (∑ a, if σ a i = j then 1 else 0)) :
    ∃ f : PairSlots D → A × V × V, Function.Injective f ∧
      (∀ x, (f x).2.1 = x.1) ∧ ∀ x, σ (f x).1 (f x).2.1 = x.2.1 := by
  let s (x : A × V × V) := x.2.1
  let t (x : A × V × V) := σ x.1 x.2.1
  let u (x : PairSlots D) := x.1
  let v (x : PairSlots D) := x.2.1
  have h (i j : V) : slots u v i j ≤ slots s t i j := by
    unfold u v
    rw [pair_slots]
    refine (room i j).trans_eq ?_
    unfold slots s t
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type,sum_eq_single i]
    · simp
    · intro x _ hx
      simp [hx]
    simp
  obtain ⟨f,hf,r,w⟩ := allocate h
  exact ⟨f,hf,congrFun r,congrFun w⟩

variable {C P : Type} [Fintype C] [Fintype P] {M : Network V C} {m : Send V ℤ C P}

omit [Fintype A] [Fintype C] [Fintype P] in
/-- Registers outside the injection are zero. Each register in the image belongs to the
correct source. The designated output vertex reads back the original symbol. -/
theorem traffic_decode (S : Schedule M m)
    (f : PairSlots D → A × V × V) (hf : Function.Injective f)
    (ht : ∀ x, σ (f x).1 (f x).2.1 = x.2.1) (R : Type) [AddCommGroup R] (x : PairSlots D → R)
    (z : PairSlots D) :
    let y := Function.extend f x (fun _ => 0)
    let a := (f z).1
    S.exchange (S.scatter (σ a) (fun i j => y (a,i,j))) z.2.1 (f z).2.2 = x z := by
  dsimp only
  rw [← ht z,S.permute]
  exact hf.extend_apply x _ z

end ShiftNet.Orders

#print axioms ShiftNet.Orders.place
#print axioms ShiftNet.Orders.traffic_decode
