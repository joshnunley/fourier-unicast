import Mathlib.Analysis.Complex.ExponentialBounds
import Fit

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

open Real Filter
variable {n w : ℕ} {a D : ℝ}


theorem tape_size [Fintype L] [Fintype P] (M : Network (Fin n) Bool)
    (hl : Fintype.card L ≤ 39) (hp : Fintype.card P ≤ 80 * (n/20) * w) (x y : Fin n) :
    M.load (Tapes (Fin (n/20)) Combined L P) x y ≤ 5000000 * n * (w+1) := by
  apply (M.shared _ x y).trans
  unfold Tapes
  rw [Fintype.card_bool,Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_prod,combined_size,Fintype.card_fin]
  have h : n / 20 ≤ n := Nat.div_le_self _ _
  have q := hp.trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 80 h))
  apply (Nat.mul_le_mul_left (2*2)
    (Nat.mul_le_mul (Nat.mul_le_mul hl hl) (Nat.add_le_add (Nat.mul_le_mul_left _ q) h))).trans
  nlinarith

theorem route_cost {M : Network (Fin n) Bool} (big : 42 ≤ n) (c : ℝ)
    (q : M.Routing c) : (Fintype.card (Fin n):ℝ)*log (Fintype.card (Fin n)) ≤ 1640*c := by
  obtain ⟨r,hr,le⟩ := radius big
  have hz := Network.route_lower q (r:=r) (by
    rw [Fintype.card_bool,Fintype.card_fin]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 5 ≤ 21) r)).trans hr)
  rw [Fintype.card_bool,Fintype.card_fin] at hz
  rw [Fintype.card_fin]
  push_cast at hz
  linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n),q.nonnegative]

theorem attain (ha : 0 ≤ a) (hD : 0 < D) (big : 42 ≤ n/20)
    (hw : (w:ℝ) ≤ D*(log (n/20 : ℕ))^a) (U : Universal (n/20) w) :
    ∃ M : Network (Fin n) Bool, Shape M ∧ Advantage M a (5000000*(D+1)) := by
  obtain ⟨P,pf,N,m,hp,ok,_⟩ := U
  obtain ⟨T,tf,A,ht,shape⟩ := fit (by omega) N
  refine ⟨A.graph,shape,⟨_,inferInstance,tape A m,schedule (all_pairs A m ok),?_⟩,
    route_cost (by omega)⟩
  intro x y
  have u := tape_size A.graph ht hp x y
  apply (Nat.cast_le.mpr u).trans
  rw [Fintype.card_fin]
  push_cast
  have h : 1 ≤ log (n:ℝ) := by
    have hn : (42:ℝ) ≤ n := by exact_mod_cast (by omega : 42 ≤ n)
    exact (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have b : (w:ℝ) ≤ D * (log n)^a := by
    apply hw.trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    exact rpow_le_rpow (log_natCast_nonneg _) (log_le_log (by exact_mod_cast
      (show 0 < n/20 by omega)) (by exact_mod_cast (Nat.div_le_self n 20))) ha
  have c : (w:ℝ)+1 ≤ (D+1)*(log n)^a := by linarith [one_le_rpow h ha]
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n)]

theorem exact_orders (ha : 0 ≤ a) (b : Fast two a) (t : Fast three a) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∃ M : Network (Fin n) Bool, Shape M ∧ Advantage M a L := by
  obtain ⟨D,hD,h⟩ := rates ha b t
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  refine ⟨5000000*(D+1),by positivity,eventually_atTop.2 ⟨20*k,?_⟩⟩
  intro n hn
  obtain ⟨big,w,hw,U,_⟩ := hk (n/20) (by omega)
  exact attain ha hD big hw U

end ShiftNet.Orders

#print axioms ShiftNet.Orders.tape_size
#print axioms ShiftNet.Orders.route_cost
#print axioms ShiftNet.Orders.attain
#print axioms ShiftNet.Orders.exact_orders
