import Endpoint

noncomputable section
open Real Filter
open scoped Topology
namespace ShiftNet.Mixing

/-- The infimum is taken anew at each size over graphs, fields and block lengths. -/
def TotalSet (d : ℝ) (n : ℕ) := {x : ℝ | 0 ≤ x ∧ AtOrder d 0 x n}
def EdgeSet (d : ℝ) (n : ℕ) := {x : ℝ | 0 ≤ x ∧ EdgeOrder d 0 x n}

def ExactLimit (A : ℕ → Set ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop, (A n).Nonempty ∧ 0 < sInf (A n)) ∧
    Tendsto (fun n : ℕ => log (sInf (A n)) / log (log (n:ℝ))) atTop (𝓝 (1/2))

theorem scaled_power {y : ℝ} (hy : 0 < y) (a : ℝ) :
    Tendsto (fun n : ℕ => log (y * (log (n:ℝ)) ^ a) / log (log (n:ℝ))) atTop (𝓝 a) := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop := tendsto_log_atTop.comp t
  have z : Tendsto (fun n : ℕ => log y / log (log (n:ℝ)) + a) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x:=log y)).div_atTop u).add_const a
  apply z.congr'
  filter_upwards [t.eventually (eventually_gt_atTop 1)] with n hn
  have h := lt_trans zero_lt_one hn
  have p := log_pos hn
  simp only [log_mul hy.ne' (rpow_pos_of_pos h a).ne',log_rpow h,add_div,
    mul_div_cancel_right₀ _ p.ne']

theorem rate_limit {A : ℕ → Set ℝ} {c : ℝ} (hc : 0 < c)
    (low : ∀ᶠ n : ℕ in atTop, ∀ x ∈ A n, c * √(log n) ≤ x)
    (up : ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, C * (log (n:ℝ)) ^ a ∈ A n) :
    ExactLimit A := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B,_,b⟩ := up 1 (by norm_num)
  have ev : ∀ᶠ n : ℕ in atTop, 1 < log (n:ℝ) ∧ (A n).Nonempty ∧ BddBelow (A n) ∧
      0 < sInf (A n) ∧ c * (log (n:ℝ)) ^ (1/2:ℝ) ≤ sInf (A n) := by
    filter_upwards [low,b,t.eventually (eventually_gt_atTop 1)] with n l y h
    have e : (A n).Nonempty := ⟨_,y⟩
    have w := le_csInf e l
    refine ⟨h,e,⟨_,l⟩,lt_of_lt_of_le (by have := lt_trans zero_lt_one h; positivity) w,?_⟩
    rwa [← sqrt_eq_rpow]
  refine ⟨ev.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩),tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    filter_upwards [ev,(scaled_power hc (1/2)).eventually (Ioi_mem_nhds ha)] with n h lt
    have p := lt_trans zero_lt_one h.1
    exact lt_of_lt_of_le lt (div_le_div_of_nonneg_right
      (log_le_log (by positivity) h.2.2.2.2) (log_pos h.1).le)
  intro a ha
  obtain ⟨m,hm,hma⟩ := exists_between ha
  obtain ⟨C,hC,y⟩ := up m hm
  filter_upwards [ev,y,(scaled_power hC m).eventually (Iio_mem_nhds hma)] with n h u lt
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (log_le_log h.2.2.2.1 (csInf_le h.2.2.1 u)) (log_pos h.1).le) lt

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.scaled_power
#print axioms ShiftNet.Mixing.rate_limit

namespace ShiftNet.Orders
open ShiftNet.Mixing

/-- Both normalizations have a limit, even with fresh choices at every size. -/
theorem exact_limits (law : LowerLaw) {d : ℝ} (hd : 3 ≤ d) :
    ExactLimit (TotalSet d) ∧ ExactLimit (EdgeSet d) := by
  have pos : 0 < d := by linarith
  have one : 1 ≤ d := by linarith
  let c := 1 / ((2:ℝ)^116 * log (2*d))
  have hc : 0 < c := by
    have : 0 < log (2*d) := log_pos (by linarith)
    unfold c
    positivity
  have low : ∀ᶠ n : ℕ in atTop, ∀ x ∈ TotalSet d n, c * √(log n) ≤ x := by
    filter_upwards [eventually_ge_atTop 4] with n big
    intro x h
    obtain ⟨_,G,g,K,k,b,hb,E⟩ := h
    let : NeZero n := ⟨by omega⟩
    have w := law K (Fin n) G d one g (by simpa using big) b hb _ E
    rw [Fintype.card_fin,rpow_zero,mul_one] at w
    have hn : 0 < n := by omega
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^2*b)
    unfold c
    linarith
  refine ⟨rate_limit hc low ?_,rate_limit (div_pos (mul_pos (by norm_num : (0:ℝ)<2) hc) pos) ?_ ?_⟩
  · intro a ha
    obtain ⟨L,hL,h⟩ := upper_exponent hd ha
    refine ⟨L,hL,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n z hn
    have lp : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
    obtain ⟨G,g,K,k,b,hb,E⟩ := z
    refine ⟨by positivity,G,g,K,k,b,hb,?_⟩
    rw [rpow_zero,mul_one]
    convert E using 1
    ring
  · filter_upwards [low] with n h
    intro x z
    obtain ⟨hx,G,g,K,k,b,hb,E⟩ := z
    rw [rpow_zero,mul_one] at E
    have f := on_edges_to_total g (by positivity) E
    rw [Fintype.card_fin] at f
    have t : d*x/2 ∈ TotalSet d n := by
      refine ⟨by positivity,G,g,K,k,b,hb,?_⟩
      rw [rpow_zero,mul_one]
      convert f using 1
      ring
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith [h _ t]
  intro a ha
  obtain ⟨L,hL,h⟩ := upper_edge_exponent hd ha
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n z hn
  have lp : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  obtain ⟨G,g,K,k,b,hb,E⟩ := z
  refine ⟨by positivity,G,g,K,k,b,hb,?_⟩
  rw [rpow_zero,mul_one]
  convert E using 1
  ring

end ShiftNet.Orders

#print axioms ShiftNet.Orders.exact_limits

