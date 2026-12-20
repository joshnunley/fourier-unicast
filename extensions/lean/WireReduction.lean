import Wiring
import PacketReduction


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


variable {A : Type} [Fintype A] {σ : A → Equiv.Perm V}
  {B k p : ℕ} {t c r L cost : ℝ} {X : V → V → ℝ}

/-- Fold the traffic instructions into integer wire counts, a single
undirected graph and a single budget. -/
theorem Assembly.wire (a : Assembly σ t c B p X)
    (scale : (B:ℝ) * (c/Fintype.card A) = k)
    (ht : 0 < t) (r1 : 2 ≤ r) (r2 : 6/t ≤ r)
    (small : (B:ℝ)*Fintype.card V ≤ cost)
    (orig : (k:ℝ)*Fintype.card A*Fintype.card V*L ≤ cost) :
    ∃ G W, Wiring σ k L G (batch B X) W ∧ Bound G (p*r) ∧ W ≤ p*cost := by
  induction a with
  | family use counts =>
    refine ⟨_,_,.family (batch_slots scale counts use),?_,by simpa using orig⟩
    exact ⟨by simp,by simp,fun _ => by simpa using (show 0 ≤ r by linarith)⟩
  | direct s vol counts =>
    refine ⟨_,_,.direct (batch_positive counts),?_,?_⟩
    · simpa using sparse_bound s ht r2
    simpa using (batch_volume counts vol).trans small
  | @splice p q X Y Z π w _ _ eqn counts ih1 ih2 =>
    obtain ⟨G,l,a,u,x⟩ := ih1
    obtain ⟨H,m,b,v,y⟩ := ih2
    obtain ⟨T,left,right,ends,integ,_⟩ := batch_split eqn counts
    refine ⟨_,_,.splice π T a b left right ends,?_,?_⟩
    · have e := (u.union v).union (permutation_bound π r1)
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul]
      exact e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul]
    apply add_le_add (add_le_add x y)
    split
    · exact (show (0:ℝ) ≤ (B:ℝ)*Fintype.card V by positivity).trans small
    rename_i ne
    have h := eqn.local_or_unit.resolve_left ne
    exact (batch_volume integ (by simp [h.rows])).trans small

variable {δ : ℝ} {blocks : A → ℕ}

theorem Reduction.wire [Nonempty A] (z : Reduction σ δ p blocks) (d : 0 < δ)
    (l : 0 ≤ L) :
    ∃ G D W, Wiring σ z.k L G D W ∧
      (∀ i j, z.b < D i j) ∧ Bound G (p*(2+72/δ)) ∧
      W ≤ 2*p*(Fintype.card V:ℝ)^2*z.b*(1+(6/δ)*L) := by
  let B := 2*Fintype.card V*z.b
  let cost := (B:ℝ)*Fintype.card V*(1+(6/δ)*L)
  have small : (B:ℝ)*Fintype.card V ≤ cost := by
    unfold cost
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have orig : (z.k:ℝ)*Fintype.card A*Fintype.card V*L ≤ cost := by
    have e : (z.k:ℝ)*Fintype.card A = B*z.c := by
      rw [← z.count,mul_assoc,div_mul_cancel₀ _ (by positivity : (Fintype.card A:ℝ) ≠ 0)]
    rw [e]
    calc
      _ = (B:ℝ)*Fintype.card V*(z.c*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right z.cost l).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)
  have r : 2 ≤ 2+72/δ := le_add_of_nonneg_right (by positivity)
  obtain ⟨G,W,a,g,b⟩ := z.stages_ok.wire z.count (by positivity) r (by
    rw [show 6/(δ/12) = 72/δ by ring]
    exact le_add_of_nonneg_left (by norm_num)) small orig
  refine ⟨G,_,W,a,?_,g,b.trans_eq ?_⟩
  · intro i j
    obtain ⟨m,hm,lt⟩ := z.delivered i j
    rw [batch,hm,Nat.floor_natCast]
    exact lt
  unfold cost B
  push_cast
  ring

/-- Every large family of permutation boxes yields all-pairs traffic
on a bounded-degree augmentation. No network converse is assumed. -/
theorem wire_reduction (d : 0 < δ) :
    ∃ (p : ℕ) (cutoff : ℝ), ∀ {U I : Type} [Fintype U] [Fintype I]
      [Nonempty U] [Nonempty I] (ρ : I → Equiv.Perm U), Function.Injective ρ →
      cutoff ≤ (Fintype.card U:ℝ) →
      (Fintype.card U:ℝ)^(δ*Fintype.card U) ≤ Fintype.card I →
      ∀ blocks : I → ℕ, (∀ i, 0 < blocks i) → ∀ L : ℝ, 0 ≤ L →
      ∃ (b k : ℕ) (G : Links U) (D : U → U → ℕ) (W : ℝ),
        0 < b ∧ 0 < k ∧ (∀ i, blocks i ∣ k) ∧ Wiring ρ k L G D W ∧
        (∀ i j, b < D i j) ∧ Bound G (p*(2+72/δ)) ∧
        W ≤ 2*p*(Fintype.card U:ℝ)^2*b*(1+(6/δ)*L) := by
  obtain ⟨n,x,e⟩ := packet_reduction d
  refine ⟨n,x,?_⟩
  intro U I _ _ _ _ ρ inj size many lengths pos L l
  obtain ⟨z⟩ := e ρ inj size many lengths pos
  obtain ⟨G,D,W,w,s,a,h⟩ := z.wire d l
  exact ⟨z.b,z.k,G,D,W,z.size,z.copies,z.aligned,w,s,a,h⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Assembly.wire
#print axioms ShiftNet.Mixing.Reduction.wire
#print axioms ShiftNet.Mixing.wire_reduction
