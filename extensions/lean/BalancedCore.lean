import Redistribute
import LightCore


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


open Real

def cut (R C : Finset V) (P : V → V → ℝ) (i j : V) :=
  if i ∈ R then if j ∈ C then P i j else 0 else 0

theorem cut_rows (R C : Finset V) (P : V → V → ℝ) (i : V) :
    (∑ j, cut R C P i j) = if i ∈ R then ∑ j ∈ C, P i j else 0 := by
  by_cases h : i ∈ R
  · simp only [cut,if_pos h,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [cut,h]

theorem cut_cols (R C : Finset V) (P : V → V → ℝ) (j : V) :
    (∑ i, cut R C P i j) = if j ∈ C then ∑ i ∈ R, P i j else 0 := by
  by_cases h : j ∈ C
  · simp only [cut,if_pos h,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [cut,h]

omit [Fintype V] in
theorem margins_of_restriction (R : Finset V) (f h : V → ℝ) (t : ℝ)
    (e : ∀ i, f i = if i ∈ R then h i else 0) (a : ∀ i, 0 ≤ f i)
    (r : ∀ i, f i ∈ rationals) (b : ∀ i ∈ R, t ≤ h i ∧ h i ≤ 1) : Margins f t := by
  refine ⟨a,?_,?_,r⟩
  · intro i
    rw [e]
    split
    · exact (b i (by assumption)).2
    exact zero_le_one
  intro i
  rw [e]
  split
  · exact fun _ => (b i (by assumption)).1
  exact fun bad => (bad rfl).elim

variable {A : Type} [Fintype A] [Nonempty A] {δ : ℝ}

omit [Fintype V] [Nonempty A] in
theorem rational_marginal (σ : A → Equiv.Perm V) (i j : V) : marginal σ i j ∈ rationals := by
  apply rationals.mul_mem (rationals.inv_mem (rational_nat _))
  apply rationals.sum_mem
  intro a _
  split
  · exact rationals.one_mem
  exact rationals.zero_mem

structure Core (σ : A → Equiv.Perm V) (δ : ℝ) (P : V → V → ℝ)
    (f g : V → ℝ) (μ : ℝ) : Prop where
  traffic : Traffic P f g
  senders : Margins f (δ/12)
  receivers : Margins g (δ/12)
  restrict : ∀ i j, P i j = 0 ∨ P i j = marginal σ i j
  cap : ∀ i j, P i j ≤ (Fintype.card V:ℝ)^(-(δ/2))
  density : δ/6 ≤ μ
  upper : μ ≤ 1
  rat : μ ∈ rationals
  mass : ∑ i, f i = Fintype.card V * μ

theorem extract [Nonempty V] (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    (hn : 1 < (Fintype.card V:ℝ)) (d : 0 < δ)
    (big : 6*log 2 ≤ δ*log (Fintype.card V))
    (many : (Fintype.card V:ℝ)^(δ*Fintype.card V) ≤ Fintype.card A) :
    ∃ P f g μ, Core σ δ P f g μ := by
  obtain ⟨M,R,C,z,w,l,b,c⟩ := large_family_core σ inj hn d big many
  let P := cut R C M
  let f i := ∑ j, P i j
  let g j := ∑ i, P i j
  let n := (Fintype.card V : ℝ)
  let μ := (∑ i, f i)/n
  have hn' : 0 < n := zero_lt_one.trans hn
  have e (i j) : P i j = 0 ∨ P i j = M i j := by
    unfold P cut
    split_ifs <;> simp
  have u (i j) : P i j = 0 ∨ P i j = marginal σ i j :=
    (e i j).elim Or.inl fun h => by rw [h]; exact w i j
  have a : Traffic P f g := by
    refine ⟨?_,?_,fun _ => rfl,fun _ => rfl⟩
    · intro i j
      rcases e i j with y|y
      · exact y.ge
      exact (z i j).1.trans_eq y.symm
    intro i j
    rcases u i j with y|y <;> rw [y]
    · exact rationals.zero_mem
    exact rational_marginal σ i j
  have s : Margins f (δ/12) := margins_of_restriction R f _ _ (cut_rows R C M)
    (fun i => sum_nonneg fun j _ => a.pos i j)
    (fun i => rationals.sum_mem fun j _ => a.rat i j) b
  have t : Margins g (δ/12) := margins_of_restriction C g _ _ (cut_cols R C M)
    (fun j => sum_nonneg fun i _ => a.pos i j)
    (fun j => rationals.sum_mem fun i _ => a.rat i j) c
  refine ⟨P,f,g,μ,a,s,t,u,?_,?_,?_,?_,?_⟩
  · intro i j
    rcases e i j with y|y <;> rw [y]
    · positivity
    exact (z i j).2.2
  · rw [show μ = (∑ i, f i)/n from rfl,le_div_iff₀ hn']
    simp only [f,P,cut_rows,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact le_trans (le_of_eq (by unfold n; ring)) l
  · apply (div_le_iff₀ hn').mpr
    exact (sum_le_sum (s:=univ) fun i _ => s.upper i).trans_eq (by simp [n])
  · exact rationals.div_mem (rationals.sum_mem fun i _ => s.rat i) (rational_nat _)
  exact (mul_div_cancel₀ _ hn'.ne').symm

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.cut_rows
#print axioms ShiftNet.Mixing.cut_cols
#print axioms ShiftNet.Mixing.margins_of_restriction
#print axioms ShiftNet.Mixing.rational_marginal
#print axioms ShiftNet.Mixing.extract
