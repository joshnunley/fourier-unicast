import Combined

noncomputable section
open Real Filter Finset
open scoped Classical
namespace ShiftNet
open Mixing Orders Width

/-- One graph, a budget for the number of admissible characteristics, and
a quota of distinct permutations served at the same per-input cost. -/
def QuotaSet (d : ℝ) (budget quota : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ ∃ G : Links (Fin n), Bound G d ∧
    ∃ S : Finset ℕ, (S.card:ℝ) ≤ budget n ∧ quota n ≤ ((menu S G x).card:ℝ)}

theorem increase {V : Type} [Fintype V] {G : Links V} {p : ℕ} {x y : ℝ} (h : x ≤ y) :
    anyField p G x ⊆ anyField p G y := by
  intro σ hs
  obtain ⟨F,f,P,H⟩ := (mem_filter.mp hs).2
  obtain ⟨b,hb,⟨C⟩⟩ := (mem_filter.mp H).2
  exact mem_filter.mpr ⟨mem_univ _,F,f,P,mem_filter.mpr ⟨mem_univ _,b,hb,
    ⟨C.expand (fun _ => Subset.rfl) (mul_le_mul_of_nonneg_left h (by positivity))⟩⟩⟩

theorem all_zero {V : Type} [Fintype V] {G : Links V} {x : ℝ} {b : ℕ} (hb : 0 < b)
    (u : ∀ σ : Equiv.Perm V, Mixing.Cheap ℚ G σ b x) :
    (menu {0} G x).card = (Fintype.card V).factorial := by
  have full : menu {0} G x = univ := by
    apply eq_univ_of_forall
    intro σ
    exact mem_biUnion.mpr ⟨0,mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,ℚ,inferInstance,
      inferInstance,mem_filter.mpr ⟨mem_univ _,b,hb,u σ⟩⟩⟩
  rw [full,card_univ,Fintype.card_perm]

/-- The quota can vary arbitrarily up to n!, even if the field, program
and block length may be chosen separately for each successful request. -/
theorem quota_limit (hc : LinearCount) {d : ℝ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {budget quota : ℕ → ℝ}
    (rangeOK : ∀ᶠ n : ℕ in atTop, 1 ≤ budget n ∧
       budget n * (n:ℝ)^(δ*n) ≤ quota n ∧ quota n ≤ (n.factorial:ℝ)) :
    ExactLimit (QuotaSet d budget quota) := by
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨cut,c,pos,low⟩ := hc t ht d
  refine rate_limit pos ?_ ?_
  · filter_upwards [rangeOK,eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop cut)] with n r hn big
    intro x z
    obtain ⟨_,G,g,S,size,many⟩ := z
    let : NeZero n := ⟨by omega⟩
    have h1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hp : 0 < (n:ℝ) := lt_trans zero_lt_one h1
    by_contra! small
    have cost (p : ℕ) :
        ((anyField p G x).card:ℝ) < (Fintype.card (Fin n):ℝ) ^ (t*Fintype.card (Fin n)) := by
      have u := low p _ G g (by simpa using big)
      rw [Fintype.card_fin] at u ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (increase small.le))) u
    have b := menu_count S cost
    rw [Fintype.card_fin] at b
    have lt : (n:ℝ) ^ (t*n) < (n:ℝ)^(δ*n) :=
      rpow_lt_rpow_of_exponent_lt h1 (mul_lt_mul_of_pos_right (by unfold t; linarith) hp)
    have w := (many.trans b).trans (mul_le_mul_of_nonneg_right size (by positivity))
    exact (not_lt_of_ge (r.2.1.trans w)) (mul_lt_mul_of_pos_left lt (lt_of_lt_of_le zero_lt_one r.1))
  intro a ha
  obtain ⟨L,hL,h⟩ := unified_upper ha
  refine ⟨4*L,by positivity,?_⟩
  filter_upwards [rangeOK,h,eventually_ge_atTop 1] with n r good hn
  obtain ⟨M,_,_,_,_,g,u⟩ := good
  have lp : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  refine ⟨by positivity,links M,⟨g.symm,g.simple,fun i => (g.degree i).trans hd⟩,
    {0},by simpa using r.1,?_⟩
  rw [all_zero hn (u ℚ).2,Fintype.card_fin]
  exact r.2.2

def QuotaLaw : Prop :=
  ∀ (d δ : ℝ), 3 ≤ d → 0 < δ → ∀ budget quota : ℕ → ℝ,
    (∀ᶠ n : ℕ in atTop, 1 ≤ budget n ∧
       budget n * (n:ℝ)^(δ*n) ≤ quota n ∧ quota n ≤ (n.factorial:ℝ)) →
    ExactLimit (QuotaSet d budget quota)

theorem all_quotas (spectral : ∀ (F : Type) [Field F], ConvexPlane F) : QuotaLaw :=
  fun _ _ hd hδ _ _ h => quota_limit (combined spectral).2.2.1 hd hδ h

end ShiftNet

#print axioms ShiftNet.increase
#print axioms ShiftNet.all_zero
#print axioms ShiftNet.quota_limit

#print axioms ShiftNet.all_quotas
