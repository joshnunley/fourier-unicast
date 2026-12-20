import BalancedCore
import PowerSpread


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


open Real

theorem Chain.rational {Q X : V → V → ℝ} {h : ℕ}
    (path : Chain Q h X) (r : ∀ i j, Q i j ∈ rationals) : ∀ i j, X i j ∈ rationals := by
  induction path with
  | base => exact r
  | step path σ ih =>
    exact fun i j => rationals.sum_mem fun k _ => rationals.mul_mem (ih i k) (r _ j)

variable {A : Type} [Fintype A] [Nonempty A] {δ : ℝ}

/-- A traffic-level certificate, including the retained original demands,
two sparse reassignments and the relabeled product. The product carries
strictly more than half the uniform all-pairs matrix. -/
structure Certificate (σ : A → Equiv.Perm V) (δ : ℝ) (h : ℕ) where
  P : V → V → ℝ
  f : V → ℝ
  g : V → ℝ
  μ : ℝ
  T : V → V → ℝ
  U : V → V → ℝ
  Q : V → V → ℝ
  X : V → V → ℝ
  core : Core σ δ P f g μ
  send : Coupling T (fun _ => μ) f (δ/12)
  receive : Coupling U (fun _ => μ) g (δ/12)
  equation : Q = productDemand P T U f g μ
  balanced : Balanced Q
  rational : ∀ i j, Q i j ∈ rationals
  small : ∀ i j, Q i j ≤ (δ/12)⁻¹ ^ 2 * (Fintype.card V:ℝ)^(-(δ/2))
  path : Chain Q h X
  result : Balanced X
  result_rat : ∀ i j, X i j ∈ rationals
  covers : ∀ i j, (Fintype.card V:ℝ)⁻¹/2 < X i j

def threshold (δ : ℝ) (h : ℕ) :=
  let C := (δ/12)⁻¹ ^ 2
  4 * C * (2*C)^h

theorem family_spread [Nonempty V] (σ : A → Equiv.Perm V) (inj : Function.Injective σ)
    (hn : 2 ≤ (Fintype.card V:ℝ)) (d : 0 < δ)
    (big : 6*log 2 ≤ δ*log (Fintype.card V))
    (many : (Fintype.card V:ℝ)^(δ*Fintype.card V) ≤ Fintype.card A)
    {h : ℕ} (size : threshold δ h <
       (Fintype.card V:ℝ) ^ (δ/2 * ((h : ℝ)+1) - 3)) :
    Nonempty (Certificate σ δ h) := by
  have n : 1 < (Fintype.card V:ℝ) := by linarith
  obtain ⟨P,f,g,μ,c⟩ := extract σ inj n d big many
  obtain ⟨T,U,u,v,q,r,x⟩ := c.traffic.balance c.senders c.receivers
    (by positivity) ((show δ/12 ≤ δ/6 by linarith).trans c.density)
    c.upper c.rat c.mass c.cap
  have w := meets_threshold (a:=δ/2) (C:=(δ/12)⁻¹ ^ 2) (h:=h) hn (by positivity) size
  obtain ⟨X,path,b,z⟩ := q.spread x n w
  exact ⟨⟨P,f,g,μ,T,U,_,X,c,u,v,rfl,q,r,x,path,b,path.rational r,z⟩⟩

/-- One choice of cutoff and chain length for all large families.
The logarithms are natural. The chain length counts relabelings. -/
theorem uniform_spread (d : 0 < δ) :
    ∃ (h : ℕ) (cutoff : ℝ), ∀ {W B : Type} [Fintype W] [Fintype B]
      [Nonempty W] [Nonempty B] (σ : B → Equiv.Perm W), Function.Injective σ →
      cutoff ≤ (Fintype.card W:ℝ) →
      (Fintype.card W:ℝ)^(δ*Fintype.card W) ≤ Fintype.card B →
      Nonempty (Certificate σ δ h) := by
  obtain ⟨h,u⟩ := exists_nat_gt (6/δ)
  have y := (div_lt_iff₀ d).mp u
  let a := δ/2 * ((h : ℝ)+1) - 3
  have pos : 0 < a := by unfold a; nlinarith
  let m := max (6*log 2/δ) (log (threshold δ h)/a+1)
  refine ⟨h,max 2 (exp m),?_⟩
  intro W B _ _ _ _ σ inj size many
  obtain ⟨hn,he⟩ := max_le_iff.mp size
  have np : 0 < (Fintype.card W:ℝ) := by positivity
  have e := log_le_log (exp_pos m) he
  rw [log_exp] at e
  obtain ⟨l,r⟩ := max_le_iff.mp e
  have s : 0 < threshold δ h := by unfold threshold; dsimp; positivity
  refine family_spread σ inj hn d (by rw [mul_comm δ]; exact (div_le_iff₀ d).mp l) many ?_
  apply (log_lt_log_iff s (rpow_pos_of_pos np _)).mp
  rw [log_rpow np,mul_comm]
  exact (div_lt_iff₀ pos).mp (by linarith only [r])

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Chain.rational
#print axioms ShiftNet.Mixing.family_spread
#print axioms ShiftNet.Mixing.uniform_spread
