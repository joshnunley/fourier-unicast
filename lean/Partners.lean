import Exchange
import Sessions
import Exponent

/-! The same graph admits unit demands with disjoint endpoints that are expensive to route. Two rounds of all-pairs exchange suffice to send one full vertex-indexed block for each demand. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {n : ℕ}

abbrev Half (n : ℕ) := Fin (10*n)

def arrange (n : ℕ) : Half n × Bool ≃ Population n :=
  Fintype.equivOfCardEq (by
    rw [population_size,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    ring)

def side (b : Bool) : Half n ↪ Population n :=
  ⟨fun i => arrange n (i,b),fun _ _ h => (Prod.mk.inj ((arrange n).injective h)).1⟩

def assign (π : Equiv.Perm (Half n)) : Equiv.Perm (Population n) :=
  (arrange n).permCongr (Equiv.prodCongr π (Equiv.swap false true))

lemma from_one_side (π : Equiv.Perm (Half n)) (i : Half n) :
    assign π (side false i) = side true (π i) := by
  change assign π (arrange n (i,false)) = arrange n (π i,true)
  rw [assign,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  simp

theorem disjoint {i j : Half n} : side false i ≠ side true j := by
  intro h
  have bad : false = true := (Prod.mk.inj ((arrange n).injective h)).2
  contradiction

theorem covers (π : Equiv.Perm (Half n)) (x : Population n) :
    (∃ i, side false i = x) ∨ (∃ i, side true (π i) = x) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (arrange n).surjective x
  cases b
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨π.symm i,by rw [Equiv.apply_symm_apply]; rfl⟩

def Partners (N : Network (Population n) Bool) (a L : ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Half n)) (P : Type) (_ : Fintype P)
    (m : Send (Population n) ℤ Bool P) (S : Schedule N m),
    (∀ (A : Type) [AddCommGroup A] (x : Population n → Population n → A) i j,
      S.exchange (S.scatter (assign π) x) (side true (π i)) j = x (side false i) j) ∧
    (∀ v u, (N.load (P ⊕ P) v u : ℝ) ≤
      2 * L * Fintype.card (Population n) * (Real.log (Fintype.card (Population n)))^a) ∧
    (∀ c : ℝ, N.Sessions (side false) (fun i => side true (π i)) c →
      Real.log (Fintype.card (Population n)) ≤ 1312*c)

theorem partners {N : Network (Population n) Bool} {a L : ℝ}
    (big : 42 ≤ n) (h : Advantage N a L) : Partners N a L := by
  obtain ⟨⟨P,pf,m,⟨S⟩,bound⟩,_⟩ := h
  obtain ⟨r,hr,le⟩ := radius (n := 10*n) (by omega)
  have large := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 5 ≤ 21) r)).trans hr
  obtain ⟨π,far⟩ := N.matching_lower (side false) (side true) (by
    rw [population_size]; ring) large
  refine ⟨π,P,pf,m,S,?_,?_,?_⟩
  · intro A _ x i j
    rw [← from_one_side,S.permute]
  · intro v u
    rw [N.twice]
    push_cast
    nlinarith only [bound v u]
  · intro c q
    have e : Real.log (Fintype.card (Population n)) ≤ 2 * Real.log ((10*n : ℕ):ℝ) := by
      rw [population_size,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,← Real.log_pow,← Nat.cast_pow]
      apply Real.log_le_log
      · exact_mod_cast (by omega : 0 < 20*n)
      · exact_mod_cast (show 20*n ≤ (10*n)^2 by nlinarith)
    linarith only [e,le,far c q]

end ShiftNet

#print axioms ShiftNet.arrange
#print axioms ShiftNet.side
#print axioms ShiftNet.assign
#print axioms ShiftNet.from_one_side
#print axioms ShiftNet.disjoint
#print axioms ShiftNet.covers
#print axioms ShiftNet.Partners
#print axioms ShiftNet.partners
