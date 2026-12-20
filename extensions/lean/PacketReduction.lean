import TransferPlan
import FamilySpread


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


variable {A : Type} [Fintype A] {σ : A → Equiv.Perm V} {t c δ : ℝ}
  {h : ℕ} {X Q : V → V → ℝ}

theorem Chain.build (path : Chain Q h X) (q : Balanced Q) (r : ∀ i j, Q i j ∈ rationals)
    (u : Build σ t c 5 Q) : Balanced X ∧ Build σ t c (6*h+5) X := by
  induction path with
  | base => exact ⟨q,u⟩
  | step path π ih =>
    rename_i n P
    rw [show 6*(n+1)+5 = 6*n+5+5+1 by omega]
    exact ⟨ih.1.join q π,ih.2.join u ih.1 q (path.rational r) r π⟩

theorem Certificate.build [Nonempty A] (p : Certificate σ δ h) (d : 0 < δ) :
    Build σ (δ/12) p.μ⁻¹ (6*h+5) p.X := by
  have pm : 0 < p.μ := lt_of_lt_of_le (by positivity) p.core.density
  suffices q : Build σ (δ/12) p.μ⁻¹ 5 p.Q from
    (p.path.build p.balanced p.rational q).2
  rw [p.equation]
  apply Build.balanced p.core.traffic p.core.senders p.core.receivers
    p.send p.receive pm p.core.rat
  apply Build.family
  · intro i j
    rw [rescale,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pm.le)
    rcases p.core.restrict i j with e|e
    · rw [e]
      exact (marginal_balanced σ).pos i j
    exact e.le
  exact fun i j => Weight.div ⟨p.core.traffic.pos i j,p.core.traffic.rat i j⟩
    ⟨pm.le,p.core.rat⟩

/-- The original block lengths are arbitrary. Every family stage has
room for an integral number of full blocks of each permutation. Every
ordered pair obtains more than b symbols at scale 2 N b. -/
structure Reduction (σ : A → Equiv.Perm V) (δ : ℝ) (stages : ℕ) (blocks : A → ℕ) where
  b : ℕ
  k : ℕ
  c : ℝ
  X : V → V → ℝ
  size : 0 < b
  copies : 0 < k
  aligned : ∀ a, blocks a ∣ k
  cost : c ≤ 6/δ
  count : ((2 * Fintype.card V * b : ℕ) : ℝ) * (c / Fintype.card A) = k
  stages_ok : Assembly σ (δ/12) c (2 * Fintype.card V * b) stages X
  delivered : ∀ i j, ∃ m : ℕ,
    ((2 * Fintype.card V * b : ℕ) : ℝ) * X i j = m ∧ b < m

theorem Certificate.reduce [Nonempty A] [Nonempty V] (p : Certificate σ δ h)
    (d : 0 < δ) (blocks : A → ℕ) (pos : ∀ a, 0 < blocks a) :
    Nonempty (Reduction σ δ (6*h+5) blocks) := by
  have pm : 0 < p.μ := lt_of_lt_of_le (by positivity) p.core.density
  let v := ∏ a, blocks a
  have hv : 0 < v := prod_pos fun a _ => pos a
  let r := p.μ⁻¹ / (Fintype.card A:ℝ)
  have rp : 0 < r := by unfold r; positivity
  have rw' : Weight r := ⟨rp.le,rationals.div_mem (rationals.inv_mem p.core.rat)
    (rational_nat _)⟩
  obtain ⟨l,hl,al⟩ := p.build d
  obtain ⟨u,hu,au⟩ := rw'.clear
  obtain ⟨z,hz,az⟩ := clear_pairs (X:=p.X) (fun i j => ⟨p.result.pos i j,p.result_rat i j⟩)
  let b := l * (z * (u * v))
  let B := 2 * Fintype.card V * b
  have hb : 0 < b := by unfold b; positivity
  have hbB : b ∣ B := dvd_mul_left _ _
  have hB : (0:ℝ) < B := by unfold B; positivity
  have sub : z * (u*v) ∣ B := (dvd_mul_left _ _).trans hbB
  have mid : u*v ∣ B := (dvd_mul_left _ _).trans sub
  obtain ⟨w,e⟩ := mid
  obtain ⟨s,y⟩ := au (u*w) (dvd_mul_right _ _)
  have k : (B:ℝ)*r = ((v*s : ℕ) : ℝ) := by
    rw [e,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,← y,Nat.cast_mul]
    ring
  have kk : 0 < v*s := by
    exact_mod_cast (mul_pos hB rp).trans_eq k
  refine ⟨⟨b,v*s,p.μ⁻¹,p.X,hb,kk,fun a => (dvd_prod_of_mem blocks
    (mem_univ a)).trans (dvd_mul_right v s),?_,k,al B ((dvd_mul_right _ _).trans hbB),?_⟩⟩
  · rw [inv_le_iff_one_le_mul₀ pm,mul_comm _ p.μ,← mul_div_assoc,le_div_iff₀ d]
    linarith only [p.core.density]
  intro i j
  obtain ⟨m,wm⟩ := az B ((dvd_mul_right _ _).trans sub) i j
  refine ⟨m,wm,?_⟩
  have n : 0 < (Fintype.card V:ℝ) := by positivity
  have ex : (B:ℝ) * ((Fintype.card V:ℝ)⁻¹/2) = b := by
    unfold B
    push_cast
    field_simp
  exact_mod_cast ex.symm.trans_lt ((mul_lt_mul_of_pos_left (p.covers i j) hB).trans_eq wm)

/-- For every fixed positive exponent, the same stage bound works for
all sufficiently large orders and all choices of original block lengths. -/
theorem packet_reduction (d : 0 < δ) :
    ∃ (stages : ℕ) (cutoff : ℝ), ∀ {W I : Type} [Fintype W] [Fintype I]
      [Nonempty W] [Nonempty I] (σ : I → Equiv.Perm W), Function.Injective σ →
      cutoff ≤ (Fintype.card W:ℝ) →
      (Fintype.card W:ℝ)^(δ*Fintype.card W) ≤ Fintype.card I →
      ∀ blocks : I → ℕ, (∀ i, 0 < blocks i) → Nonempty (Reduction σ δ stages blocks) := by
  obtain ⟨n,x,e⟩ := uniform_spread d
  refine ⟨6*n+5,x,?_⟩
  intro W I _ _ _ _ σ inj size many blocks pos
  obtain ⟨p⟩ := e σ inj size many
  exact p.reduce d blocks pos

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Chain.build
#print axioms ShiftNet.Mixing.Certificate.build
#print axioms ShiftNet.Mixing.Certificate.reduce
#print axioms ShiftNet.Mixing.packet_reduction
