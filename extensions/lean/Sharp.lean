import Counting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real Filter
namespace ShiftNet.Mixing

/-- The total-send lower bound. The field, block length and graph are all free. -/
def LowerLaw : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [Nonempty V] (G : Links V)
    (d : ℝ), 1 ≤ d → Bound G d → 4 ≤ Fintype.card V →
    ∀ (b : ℕ), 0 < b → ∀ c : ℝ, ExchangeCode K G b c →
      1/(2^116 * log (2*d)) * (Fintype.card V:ℝ)^2 * b * √(log (Fintype.card V)) ≤ c

def AtOrder (d a L : ℝ) (n : ℕ) : Prop :=
  ∃ (G : Links (Fin n)), Bound G d ∧
    ∃ (K : Type) (_ : Field K) (b : ℕ), 0 < b ∧
      ExchangeCode K G b (L*n^2*b*(log n)^a)

def Achievable (d : ℝ) : Set ℝ :=
  {a | ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, AtOrder d a L n}

def AlongSequence (d : ℝ) : Set ℝ :=
  {a | ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop, AtOrder d a L n}

theorem sequence_bound (law : LowerLaw) {d a : ℝ} (hd : 1 ≤ d)
    (ha : a ∈ AlongSequence d) : 1/2 ≤ a := by
  obtain ⟨L,_,many⟩ := ha
  by_contra! h
  let c := 1/((2:ℝ)^116 * log (2*d))
  have hl : 0 < log (2*d) := log_pos (by linarith)
  have hc : 0 < c := by unfold c; positivity
  have lim : Tendsto (fun n : ℕ => (log n) ^ (1/2-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,⟨G,g,K,k,b,hb,E⟩,hn,gt⟩ := (many.and_eventually
    ((eventually_ge_atTop 4).and (lim.eventually (eventually_gt_atTop (L/c))))).exists
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lp := log_pos hn'
  let : NeZero n := ⟨by omega⟩
  have t := law K (Fin n) G d hd g (by simpa using hn) b hb _ E
  rw [Fintype.card_fin,sqrt_eq_rpow] at t
  change c * (n:ℝ)^2 * b * (log n)^(1/2:ℝ) ≤ _ at t
  change L/c < (log n)^(1/2-a) at gt
  rw [rpow_sub lp,div_lt_div_iff₀ hc (by positivity)] at gt
  have strict := mul_lt_mul_of_pos_right gt (show 0 < (n:ℝ)^2*b by positivity)
  linarith

theorem sharp_exponent (law : LowerLaw) {d : ℝ} (hd : 1 ≤ d)
    (up : ∀ a : ℝ, 1/2 < a → a ∈ Achievable d) :
    IsGLB (Achievable d) (1/2) ∧ IsGLB (AlongSequence d) (1/2) := by
  have incl : Achievable d ⊆ AlongSequence d := by
    rintro _ ⟨L,hL,z⟩
    exact ⟨L,hL,z.frequently⟩
  exact ⟨⟨fun _ h => sequence_bound law hd (incl h),
    fun _ z => le_of_forall_gt_imp_ge_of_dense (fun x hx => z (up x hx))⟩,
    ⟨fun _ h => sequence_bound law hd h,
      fun _ z => le_of_forall_gt_imp_ge_of_dense (fun x hx => z (incl (up x hx)))⟩⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.LowerLaw
#print axioms ShiftNet.Mixing.sequence_bound
#print axioms ShiftNet.Mixing.sharp_exponent
