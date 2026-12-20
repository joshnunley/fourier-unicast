import DemandMix

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]

variable {P Q : V → V → ℝ} {b : ℝ}

/-- The chain has h relabelings and h+1 copies of the original demand. -/
inductive Chain (Q : V → V → ℝ) : ℕ → (V → V → ℝ) → Prop where
  | base : Chain Q 0 Q
  | step {h P} (path : Chain Q h P) (σ : Equiv.Perm V) : Chain Q (h+1) (joined P Q σ)

theorem variance_nonneg (P : V → V → ℝ) : 0 ≤ variance P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem Balanced.cap (q : Balanced Q) (c : ∀ i j, Q i j ≤ b) :
    variance Q ≤ Fintype.card V*b := by
  have r (i : V) : ∑ j, (dev Q i j)^2 ≤ b := by
    let u := (Fintype.card V:ℝ)⁻¹
    have h (j) : (dev Q i j)^2 ≤ (b-u)*Q i j - u * dev Q i j := by
      have p := mul_le_mul_of_nonneg_right (c i j) (q.pos i j)
      change (Q i j - u)^2 ≤ (b-u)*Q i j - u*(Q i j-u)
      nlinarith
    refine (sum_le_sum (fun j _ => h j)).trans ?_
    rw [sum_sub_distrib,← mul_sum,← mul_sum,q.rows,q.dev_row,mul_one,mul_zero,sub_zero]
    exact sub_le_self _ (by unfold u; positivity)
  exact (sum_le_sum (fun i _ => r i)).trans_eq (by simp)

theorem Balanced.iterate (q : Balanced Q) (c : ∀ i j, Q i j ≤ b)
    (n : 1 < (Fintype.card V:ℝ)) (h : ℕ) :
    ∃ P, Chain Q h P ∧ Balanced P ∧ variance P ≤
      (Fintype.card V:ℝ)*b*((Fintype.card V:ℝ)*b/(Fintype.card V-1:ℝ))^h := by
  have z := q.cap c
  have u := (variance_nonneg Q).trans z
  induction h with
  | zero => exact ⟨Q,.base,q,by simpa using z⟩
  | succ h ih =>
    obtain ⟨P,path,p,t⟩ := ih
    obtain ⟨σ,e⟩ := p.pick q
    refine ⟨_,.step path σ,p.join q σ,?_⟩
    rw [pow_succ,← mul_assoc,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr n),mul_comm]
    exact e.trans (mul_le_mul t z (variance_nonneg Q) ((variance_nonneg P).trans t))

theorem every_entry (p : variance P < ((Fintype.card V:ℝ)⁻¹/2)^2) (i j : V) :
    (Fintype.card V:ℝ)⁻¹/2 < P i j := by
  have u : (dev P i j)^2 ≤ variance P :=
    (single_le_sum (f:=fun k => (dev P i k)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (single_le_sum (f:=fun r => ∑ k, (dev P r k)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have l := u.trans_lt p
  unfold dev at l
  have g : 0 ≤ (Fintype.card V:ℝ)⁻¹ := by positivity
  by_contra! t
  nlinarith

/-- A finite sufficient inequality for a chain to dominate half of all-pairs traffic. -/
theorem Balanced.spread (q : Balanced Q) (c : ∀ i j, Q i j ≤ b)
    (n : 1 < (Fintype.card V:ℝ)) {h : ℕ}
    (t : (Fintype.card V:ℝ)*b*((Fintype.card V:ℝ)*b/(Fintype.card V-1:ℝ))^h <
      ((Fintype.card V:ℝ)⁻¹/2)^2) :
    ∃ P, Chain Q h P ∧ Balanced P ∧ ∀ i j, (Fintype.card V:ℝ)⁻¹/2 < P i j := by
  obtain ⟨P,path,p,e⟩ := q.iterate c n h
  exact ⟨P,path,p,every_entry (e.trans_lt t)⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.variance_nonneg
#print axioms ShiftNet.Mixing.Balanced.cap
#print axioms ShiftNet.Mixing.Balanced.iterate
#print axioms ShiftNet.Mixing.every_entry
#print axioms ShiftNet.Mixing.Balanced.spread
