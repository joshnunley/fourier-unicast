import CodedReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

open Real

/-- All-pairs lower bound, measured over all directed scalar transmissions.
The cost is normalized per independent input symbol. -/
def ExchangeFloor (K : Type) [CommRing K] (deg n c : ℝ) :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : Links V), Bound G deg →
  n ≤ (Fintype.card V:ℝ) → ∀ (b : ℕ), 0 < b → ∀ (W : ℝ), ExchangeCode K G b W →
  c * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ W

def feasible [Fintype V] (K : Type) [CommRing K] (G : Links V) (L : ℝ) :=
  univ.filter fun perm : Equiv.Perm V => ∃ b, 0 < b ∧ Cheap K G perm b L

variable [Fintype V] [Nonempty V] {G : Links V} {δ D L c n : ℝ}

omit [Nonempty V] in
theorem feasible_codes :
    ∃ b : (feasible K G L) → ℕ, (∀ i, 0 < b i) ∧
      ∀ i, Cheap K G i.val (b i) L := by
  have h (i : feasible K G L) : ∃ m, 0 < m ∧ Cheap K G i.val m L :=
    (mem_filter.mp i.property).2
  choose b pb hb using h
  exact ⟨b,pb,hb⟩

theorem permutation_count (d : 0 < δ) (deg : ℝ) :
    ∃ r : ℝ, ∀ n c : ℝ, 0 < c → ∃ cutoff scale : ℝ, 0 < scale ∧
    ∀ {K : Type} [CommRing K], ExchangeFloor K (deg+r) n c →
    ∀ {W : Type} [Fintype W] [Nonempty W] (G : Links W), Bound G deg →
      cutoff ≤ (Fintype.card W:ℝ) →
      ((feasible K G (scale*√(log (Fintype.card W)))).card:ℝ) <
        (Fintype.card W:ℝ)^(δ*Fintype.card W) := by
  obtain ⟨p,x,red⟩ := code_reduction d
  refine ⟨p*(2+72/δ),?_⟩
  intro n c hc
  let t := (p:ℝ)+1
  have tp : 0 < t := by unfold t; positivity
  let a := c * δ / (24*t)
  have ap : 0 < a := by unfold a; positivity
  refine ⟨max (max x n) (exp ((8*t/c)^2)),a,ap,?_⟩
  intro K _ low W _ _ G g size
  let N := (Fintype.card W:ℝ)
  have np : 0 < N := by unfold N; positivity
  let y := √(log N)
  have yp : 0 ≤ y := sqrt_nonneg _
  obtain ⟨z,e⟩ := max_le_iff.mp size
  obtain ⟨zx,zn⟩ := max_le_iff.mp z
  have ge : 8*t/c ≤ y := by
    have h := log_le_log (exp_pos _) e
    rw [log_exp] at h
    exact (le_sqrt_of_sq_le h)
  let R := feasible K G (a*y)
  by_contra! h
  have hpos : 0 < (R.card:ℝ) := (rpow_pos_of_pos np _).trans_le h
  have hr : 0 < R.card := by exact_mod_cast hpos
  let _ : Nonempty R := by
    obtain ⟨i,hi⟩ := card_pos.mp hr
    exact ⟨⟨i,hi⟩⟩
  obtain ⟨blocks,hb,pb⟩ := feasible_codes (K:=K) (G:=G) (L:=a*y)
  have many : N^(δ*N) ≤ (Fintype.card R:ℝ) := by rw [Fintype.card_coe]; exact h
  obtain ⟨b,H,v,_,hg,code⟩ := red (fun i : R => i.val) Subtype.val_injective zx many
    G deg g blocks hb (a*y) (mul_nonneg ap.le yp) pb
  have w := low H hg zn b v _ code
  have m : c*y ≤ 2*p*(1+(6/δ)*(a*y)) := by
    apply le_of_mul_le_mul_left _ (show 0 < N^2*(b:ℝ) by positivity)
    change c*N^2*b*y ≤ 2*p*N^2*b*(1+(6/δ)*(a*y)) at w
    linarith only [w]
  have e' : 2*t*(1+(6/δ)*(a*y)) = 2*t+c*y/2 := by
    unfold a
    field_simp
    ring
  have big : 8*t ≤ y*c := (div_le_iff₀ hc).mp ge
  have lt : (p:ℝ) ≤ t := le_add_of_nonneg_right zero_le_one
  have v' := m.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lt (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  linarith only [v',e',big,tp]

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.feasible_codes
#print axioms ShiftNet.Mixing.permutation_count
