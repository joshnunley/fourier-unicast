import Layer
import Abelian

/-! Two layers with coprime multipliers give a universal network code, with the fractional routing benchmark on precisely the same graph. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
abbrev Combined := Panel ⊕ Panel

variable {n w : ℕ} {a b : ℤ}

def Universal (n w : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (N : Network (Fin n) Combined)
    (m : Send (Fin n) ℤ Combined P),
    Fintype.card P ≤ 80 * n * w ∧
    AllPairs N m ∧
    (∀ (A : Type) [AddCommGroup A] (v u : Fin n),
      Learns N (specialize A m) u (fun x => x v u)) ∧
    (∀ v, (N.neighbors v).card ≤ 20) ∧
    (∀ v u, N.load P v u ≤ 1600 * n * w) ∧
    ∀ r : ℕ, 2 * 21^r ≤ n → ∀ cap : ℝ, N.Routing cap → (n:ℝ) * r ≤ 40 * cap

theorem overlay_bound (x : Layer a n w) (y : Layer b n w) (cop : IsCoprime a b) :
    Universal n w := by
  obtain ⟨P,pf,N,m,k,hp,ok⟩ := x
  obtain ⟨Q,qf,M,l,e,hq,yes⟩ := y
  have hpq : Fintype.card (P ⊕ Q) ≤ 80 * n * w := by
    rw [Fintype.card_sum]
    linarith only [hp,hq]
  have hr := recover ok yes cop.pow
  have hc : Fintype.card Combined = 10 := by simp [Combined,Panel,Port]
  refine ⟨P ⊕ Q,inferInstance,overlay N M,combine m l,hpq,hr,?_,?_,?_,?_⟩
  · intro A _ v u
    exact abelian hr v u
  · intro v
    have h := (overlay N M).degree v
    rw [hc] at h
    exact h
  · intro v u
    refine ((overlay N M).shared (P ⊕ Q) v u).trans ?_
    rw [hc]
    linarith only [hpq]
  · intro r h cap q
    have h₁ := Network.route_lower q (r := r) (by rw [hc,Fintype.card_fin]; exact h)
    rw [hc,Fintype.card_fin] at h₁
    norm_num at h₁
    exact h₁

theorem two_three (x : Layer 2 n w) (y : Layer 3 n w) : Universal n w :=
  overlay_bound x y ⟨-1,1,by norm_num⟩

end ShiftNet

#print axioms ShiftNet.Universal
#print axioms ShiftNet.overlay_bound
#print axioms ShiftNet.two_three
