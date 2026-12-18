import Rate

/-! A logarithmic exponent for the uniform coding capacity, compared on the very same graph with arbitrary real fractional flows. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open Real Filter
variable {a D : ℝ} {V C : Type} [Fintype V] [Fintype C] {n : ℕ}

def Advantage (N : Network V C) (a D : ℝ) : Prop :=
  (∃ (P : Type) (_ : Fintype P) (m : Send V ℤ C P),
    Nonempty (Schedule N m) ∧
    ∀ u v, (N.load P u v : ℝ) ≤ D * Fintype.card V * (log (Fintype.card V))^a) ∧
  ∀ c : ℝ, N.Routing c → (Fintype.card V : ℝ) * log (Fintype.card V) ≤ 1640*c

theorem from_rate {w : ℕ} (ha : 0 ≤ a) (hD : 0 < D) (big : 42 ≤ n)
    (hw : (w:ℝ) ≤ D * (log n)^a) (x : Universal n w) (y : Regular n w) :
    (∃ N : Network (Fin n) Combined, (∀ v, (N.neighbors v).card ≤ 20) ∧
      Advantage N a (64080*D)) ∧
    (∃ N : Network (Population n) Bool, (∀ v, (N.neighbors v).card = 3) ∧
      (∀ v u, N.adjacent v u → v.2.2 ≠ u.2.2) ∧ Advantage N a (64080*D)) := by
  obtain ⟨P,pf,N,m,_,h,_,deg,cap,low⟩ := x
  obtain ⟨Q,qf,M,z,s,reg,bi,cap',low'⟩ := y
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨⟨N,deg,⟨P,pf,m,schedule h,?_⟩,?_⟩,⟨M,reg,bi,⟨Q,qf,z,s,?_⟩,?_⟩⟩
  · intro v u
    rw [Fintype.card_fin]
    have c : (N.load P v u:ℝ) ≤ 1600 * (n:ℝ) * w := by exact_mod_cast cap v u
    nlinarith only [c,mul_le_mul_of_nonneg_left hw hn.le,
      mul_nonneg hn.le (Nat.cast_nonneg w)]
  · intro c f
    obtain ⟨r,hr,le⟩ := radius big
    rw [Fintype.card_fin]
    nlinarith only [mul_le_mul_of_nonneg_left le hn.le,low r hr c f]
  · intro v u
    let k := 20*n
    have hkn : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ 20*n by omega)
    have l := rpow_le_rpow (log_natCast_nonneg _) (log_le_log hn hkn) ha
    have bound := hw.trans (mul_le_mul_of_nonneg_left l hD.le)
    have c : (M.load Q v u:ℝ) ≤ 64080 * (k:ℝ) * w := by exact_mod_cast cap' v u
    rw [population_size]
    exact c.trans ((mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 64080*k)).trans
      (by unfold k; exact le_of_eq (by ring)))
  · intro c f
    rw [population_size]
    obtain ⟨r,hr,le⟩ := radius (n := 20*n) (by omega)
    have h₁ := low' r ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 5 ≤ 21) r)).trans hr) c f
    have h₂ := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (20*n))
    push_cast at h₂ ⊢
    nlinarith only [h₁,h₂,f.nonnegative]

theorem exponent (ha : 0 ≤ a) (b : Fast two a) (t : Fast three a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      (∃ N : Network (Fin n) Combined, (∀ v, (N.neighbors v).card ≤ 20) ∧
        Advantage N a L) ∧
      (∃ N : Network (Population n) Bool, (∀ v, (N.neighbors v).card = 3) ∧
        (∀ v u, N.adjacent v u → v.2.2 ≠ u.2.2) ∧ Advantage N a L) := by
  obtain ⟨D,hD,h⟩ := rates ha b t
  refine ⟨64080*D,by positivity,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨big,w,hw,x,y⟩ := hn
  exact from_rate ha hD big hw x y

end ShiftNet

#print axioms ShiftNet.Advantage
#print axioms ShiftNet.from_rate
#print axioms ShiftNet.exponent
