import Transport


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


structure Traffic (P : V → V → ℝ) (f g : V → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  rat : ∀ i j, P i j ∈ rationals
  rows : ∀ i, ∑ j, P i j = f i
  cols : ∀ j, ∑ i, P i j = g j

def turn (P : V → V → ℝ) (j i : V) := P i j

/-- Divide each old row proportionally among its new senders.
Division by zero is immaterial, because a zero margin forces both
the row and the incident coupling entries to vanish. -/
def distribute (T P : V → V → ℝ) (f : V → ℝ) (u j : V) :=
  ∑ i, T u i * (P i j / f i)

variable {P T : V → V → ℝ} {f g : V → ℝ} {μ t b : ℝ}

theorem Traffic.turn (p : Traffic P f g) : Traffic (turn P) g f :=
  ⟨fun i j => p.pos j i,fun i j => p.rat j i,p.cols,p.rows⟩

theorem Traffic.total (p : Traffic P f g) : ∑ i, f i = ∑ j, g j := by
  simp only [← p.rows, ← p.cols]
  rw [sum_comm]

theorem Traffic.point (p : Traffic P f g) (i j : V) : P i j ≤ f i := by
  rw [← p.rows]
  exact single_le_sum (fun j _ => p.pos i j) (mem_univ _)

theorem Coupling.point (c : Coupling T (fun _ => μ) f t) (u i : V) : T u i ≤ f i := by
  rw [← c.right]
  exact single_le_sum (fun u _ => c.pos u i) (mem_univ _)

theorem Traffic.transfer (p : Traffic P f g) (a : Margins f t)
    (c : Coupling T (fun _ => μ) f t) :
    Traffic (distribute T P f) (fun _ => μ) g := by
  refine ⟨fun u j => sum_nonneg fun i _ => mul_nonneg (c.pos u i)
    (div_nonneg (p.pos i j) (a.pos i)),
    fun u j => rationals.sum_mem fun i _ => rationals.mul_mem (c.rat u i)
      (rationals.div_mem (p.rat i j) (a.rat i)),?_,?_⟩
  · intro u
    unfold distribute
    rw [sum_comm,← c.left u]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_sum,div_eq_mul_inv,← sum_mul,p.rows]
    by_cases h : f i = 0
    · have z := (c.point u i).trans_eq h
      rw [le_antisymm z (c.pos u i),zero_mul]
    rw [mul_inv_cancel₀ h,mul_one]
  intro j
  unfold distribute
  rw [sum_comm,← p.cols]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,c.right]
  by_cases h : f i = 0
  · have z := (p.point i j).trans_eq h
    rw [h,zero_mul,le_antisymm z (p.pos i j)]
  exact mul_div_cancel₀ _ h

theorem Traffic.bound (p : Traffic P f g) (a : Margins f t)
    (c : Coupling T (fun _ => μ) f t) (ht : 0 < t)
    (cap : ∀ i j, P i j ≤ b) (u j : V) :
    distribute T P f u j ≤ μ * (b/t) := by
  have pos := (p.pos u j).trans (cap u j)
  have h (i) : P i j / f i ≤ b / t := by
    by_cases e : f i = 0
    · rw [e,div_zero]
      exact div_nonneg pos ht.le
    exact (div_le_div_of_nonneg_right (cap i j) (a.pos i)).trans
      (div_le_div_of_nonneg_left pos ht (a.gap i e))
  have k := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (c.pos u i))
  rw [← sum_mul,c.left] at k
  exact k

def productDemand (P T U : V → V → ℝ) (f g : V → ℝ) (μ : ℝ) (i j : V) :=
  distribute U (turn (distribute T P f)) g j i / μ

theorem Traffic.normalize (p : Traffic P (fun _ => μ) (fun _ => μ)) (hm : 0 < μ) :
    Balanced (fun i j => P i j / μ) where
  pos i j := div_nonneg (p.pos i j) hm.le
  rows i := by simp only [div_eq_mul_inv,← sum_mul,p.rows,mul_inv_cancel₀ hm.ne']
  cols j := by simp only [div_eq_mul_inv,← sum_mul,p.cols,mul_inv_cancel₀ hm.ne']

theorem Traffic.balance (p : Traffic P f g) (a : Margins f t) (b' : Margins g t)
    (ht : 0 < t) (hm : t ≤ μ) (mu : μ ≤ 1) (mr : μ ∈ rationals)
    (tot : ∑ i, f i = Fintype.card V * μ) (cap : ∀ i j, P i j ≤ b) :
    ∃ T U, Coupling T (fun _ => μ) f t ∧ Coupling U (fun _ => μ) g t ∧
      Balanced (productDemand P T U f g μ) ∧
      (∀ i j, productDemand P T U f g μ i j ∈ rationals) ∧
      ∀ i j, productDemand P T U f g μ i j ≤ t⁻¹ ^ 2 * b := by
  have hp := ht.trans_le hm
  have u : Margins (fun _ : V => μ) t :=
    ⟨fun _ => hp.le,fun _ => mu,fun _ _ => hm,fun _ => mr⟩
  have e : ∑ _i : V, μ = ∑ i, f i := by simp [tot]
  obtain ⟨T,c⟩ := coupling u a e
  obtain ⟨U,d⟩ := coupling u b' (e.trans p.total)
  have l := (p.transfer a c).turn
  have r := (l.transfer b' d).turn
  refine ⟨T,U,c,d,r.normalize hp,fun i j => rationals.div_mem (r.rat i j) mr,?_⟩
  intro i j
  have x := l.bound b' d ht (fun j i => p.bound a c ht cap i j) j i
  have y := div_le_div_of_nonneg_right x hp.le
  refine y.trans ?_
  rw [mul_div_cancel_left₀ _ hp.ne']
  have hb := (p.pos i j).trans (cap i j)
  calc
    _ ≤ 1 * (b/t) / t := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right mu (div_nonneg hb ht.le)) ht.le
    _ = _ := by simp only [div_eq_mul_inv]; ring

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Traffic.turn
#print axioms ShiftNet.Mixing.Traffic.total
#print axioms ShiftNet.Mixing.Traffic.point
#print axioms ShiftNet.Mixing.Coupling.point
#print axioms ShiftNet.Mixing.Traffic.transfer
#print axioms ShiftNet.Mixing.Traffic.bound
#print axioms ShiftNet.Mixing.Traffic.normalize
#print axioms ShiftNet.Mixing.Traffic.balance
