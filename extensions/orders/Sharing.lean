import Padding

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
open ShiftNet.Mixing

variable {V : Type} [Fintype V]

private theorem wt {x : ℚ} (hx : 0 ≤ x) : Weight (x:ℝ) :=
  ⟨by exact_mod_cast hx,RingHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩

/-- A finite list of equally sized permutation blocks dominates all demands.
The same list works over every alphabet. -/
theorem time_share {X : V → V → ℚ} (h : Traffic X) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (σ : A → Equiv.Perm V) (D : V → V → ℕ),
      (∀ i j, (D i j : ℝ) = Fintype.card A * (X i j : ℝ)) ∧
      ∀ i j, D i j ≤ ∑ a, if σ a i = j then 1 else 0 := by
  obtain ⟨w,hw,u,z⟩ := mixture h
  obtain ⟨b,hb,wc⟩ := clear_weights (f:=fun p => (w p : ℝ)) (fun p => wt (hw p))
  obtain ⟨c,hc,xc⟩ := clear_pairs (X:=fun i j => (X i j : ℝ)) (fun i j => wt (h.1 i j))
  let k := b*c
  have hk : 0 < k := Nat.mul_pos hb hc
  choose n hn using (wc k (dvd_mul_right _ _))
  choose D hd using (xc k (dvd_mul_left _ _))
  let A := Σ p : Equiv.Perm V, Fin (n p)
  have ca : Fintype.card A = k := by
    simp only [A,Fintype.card_sigma,Fintype.card_fin]
    have hz : ∑ p, (w p : ℝ) = 1 := by exact_mod_cast u
    have t : ∑ p, (n p:ℝ) = k := by
      simp_rw [← hn]
      rw [← mul_sum,hz,mul_one]
    exact_mod_cast t
  have na : Nonempty A := Fintype.card_pos_iff.mp (ca.trans_gt hk)
  refine ⟨A,inferInstance,na,Sigma.fst,D,fun i j => by rw [ca,hd],?_⟩
  intro i j
  have e : (X i j:ℝ) ≤ ∑ p, (w p : ℝ) * (if p i = j then 1 else 0) := by
    have e := Rat.cast_le (K:=ℝ) |>.mpr (z i j)
    push_cast at e
    simpa only [apply_ite (fun t : ℚ => (t:ℝ)),Rat.cast_one,Rat.cast_zero] using e
  rw [Fintype.sum_sigma]
  change D i j ≤ ∑ p : Equiv.Perm V, ∑ _ : Fin (n p), if p i = j then 1 else 0
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have a := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)
  rw [hd,mul_sum] at a
  simp_rw [← mul_assoc,hn] at a
  exact_mod_cast a

end ShiftNet.Orders

#print axioms ShiftNet.Orders.time_share
