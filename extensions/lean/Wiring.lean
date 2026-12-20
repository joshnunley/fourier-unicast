import WireGraph


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


variable {A : Type} [Fintype A]

/-- Integer-sized interfaces. These are counts of symbols, without normalization.
The cost parameter is an upper bound on the number of scalar transmissions
given permutation boxes of cost at most L per input symbol. -/
inductive Wiring (σ : A → Equiv.Perm V) (k : ℕ) (L : ℝ) :
    Links V → (V → V → ℕ) → ℝ → Prop where
  | family {D : V → V → ℕ}
      (slots : ∀ i j, D i j ≤ k * (∑ a, if σ a i = j then 1 else 0)) :
      Wiring σ k L (fun _ => ∅) D ((k:ℝ)*Fintype.card A*Fintype.card V*L)
  | direct {D : V → V → ℕ} {G : Links V}
      (links : onLinks G (fun i j => 0 < D i j)) :
      Wiring σ k L G D ((∑ i, ∑ j, D i j : ℕ) : ℝ)
  | splice {D E F : V → V → ℕ} {G H : Links V} {l r : ℝ} (π : Equiv.Perm V)
      (w : V → V → V → ℕ)
      (a : Wiring σ k L G D l) (b : Wiring σ k L H E r)
      (left : ∀ i u, ∑ j, w i u j = D i u)
      (right : ∀ u j, ∑ i, w i u j = E (π u) j)
      (ends : ∀ i j, ∑ u, w i u j = F i j) :
      Wiring σ k L (fun i => (G i ∪ H i) ∪ extra (fun x y => π x = y) i) F
        (l+r+if π = Equiv.refl V then 0 else ((∑ i, ∑ j, D i j : ℕ) : ℝ))

def batch (B : ℕ) (X : V → V → ℝ) (i j : V) : ℕ := ⌊(B : ℝ)*X i j⌋₊

variable {B : ℕ} {X Y Z : V → V → ℝ}

omit [Fintype V] in
theorem batch_eq (u : ∀ i j, Packets B (X i j)) (i j : V) :
    (batch B X i j:ℝ) = B * X i j := by
  obtain ⟨m,h⟩ := u i j
  unfold batch
  rw [h,Nat.floor_natCast]

theorem batch_volume (u : ∀ i j, Packets B (X i j))
    (v : ∑ i, ∑ j, X i j ≤ Fintype.card V) :
    ((∑ i, ∑ j, batch B X i j : ℕ) : ℝ) ≤ (B:ℝ)*Fintype.card V := by
  simp only [Nat.cast_sum,batch_eq u,← mul_sum]
  exact mul_le_mul_of_nonneg_left v (Nat.cast_nonneg B)

theorem batch_positive (u : ∀ i j, Packets B (X i j)) :
    onLinks (extra (fun i j => 0 < X i j)) (fun i j => 0 < batch B X i j) := by
  intro i j h
  apply extra_on
  by_contra! e
  have q := (batch_eq u i j).trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg B) e)
  exact (not_lt.mpr q) (by exact_mod_cast h)

omit [Fintype V] in
theorem batch_slots {σ : A → Equiv.Perm V} {k : ℕ} {c : ℝ}
    (scale : (B:ℝ) * (c/Fintype.card A) = k)
    (u : ∀ i j, Packets B (X i j)) (m : ∀ i j, X i j ≤ c * marginal σ i j) (i j : V) :
    batch B X i j ≤ k * (∑ a, if σ a i = j then 1 else 0) := by
  have v := mul_le_mul_of_nonneg_left (m i j) (Nat.cast_nonneg B : (0:ℝ) ≤ B)
  have e : (batch B X i j:ℝ) ≤ k * (∑ a, if σ a i = j then (1:ℝ) else 0) := by
    rw [batch_eq u,← scale]
    exact v.trans_eq (by unfold marginal; rw [div_eq_mul_inv]; ring)
  exact_mod_cast e

theorem batch_split {π : Equiv.Perm V} {w : V → V → V → ℝ}
    (s : Split X Y Z π w) (u : ∀ i k j, Packets B (w i k j)) :
    ∃ W : V → V → V → ℕ,
      (∀ i k, ∑ j, W i k j = batch B X i k) ∧
      (∀ k j, ∑ i, W i k j = batch B Y (π k) j) ∧
      (∀ i j, ∑ k, W i k j = batch B Z i j) ∧
      (∀ i k, Packets B (X i k)) ∧ (∀ i j, Packets B (Z i j)) := by
  unfold Packets at u
  choose W e using u
  have a (i k) : (B:ℝ)*X i k = ((∑ j, W i k j : ℕ):ℝ) := by
    rw [← s.left,mul_sum]
    simp only [e,Nat.cast_sum]
  have b (k j) : (B:ℝ)*Y (π k) j = ((∑ i, W i k j : ℕ):ℝ) := by
    rw [← s.right,mul_sum]
    simp only [e,Nat.cast_sum]
  have c (i j) : (B:ℝ)*Z i j = ((∑ k, W i k j : ℕ):ℝ) := by
    rw [← s.endpts,mul_sum]
    simp only [e,Nat.cast_sum]
  refine ⟨W,?_,?_,?_,fun i k => ⟨_,a i k⟩,fun i j => ⟨_,c i j⟩⟩
  · intro i k
    rw [batch,a,Nat.floor_natCast]
  · intro k j
    rw [batch,b,Nat.floor_natCast]
  intro i j
  rw [batch,c,Nat.floor_natCast]

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.batch_eq
#print axioms ShiftNet.Mixing.batch_volume
#print axioms ShiftNet.Mixing.batch_positive
#print axioms ShiftNet.Mixing.batch_slots
#print axioms ShiftNet.Mixing.batch_split
