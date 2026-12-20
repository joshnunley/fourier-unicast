import Exact

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

open Real Filter
variable {n w : ℕ} {a D : ℝ}


abbrev Pairing (n : ℕ) := (Fin (n/2) × Bool) ↪ Fin n

theorem pairing (n : ℕ) : Nonempty (Pairing n) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega)

theorem hard_pairs (M : Network (Fin n) Bool) (big : 84 ≤ n) :
    ∃ (s : Pairing n) (perm : Equiv.Perm (Fin n)),
      (∀ i, perm (s (i,false)) = s (i,true)) ∧
      ∀ c : ℝ, M.Sessions (fun i => s (i,false)) (fun i => s (i,true)) c →
          log (n:ℝ) ≤ 2952*c := by
  obtain ⟨e⟩ := pairing n
  let t : Fin (n/2) ↪ Fin n := ⟨fun i => e (i,true),fun _ _ h => (Prod.mk.inj (e.injective h)).1⟩
  obtain ⟨r,hr,hlog⟩ := radius (n:=n/2) (by omega)
  obtain ⟨σ,hs⟩ := M.separated (fun i => e (i,false)) t
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 5 ≤ 21) r)).trans hr)
  let turn : Equiv.Perm (Fin (n/2) × Bool) :=
    ⟨fun z => if z.2 then (σ z.1,true) else (z.1,false),
     fun z => if z.2 then (σ.symm z.1,true) else (z.1,false),
     by rintro ⟨i,_|_⟩ <;> simp,by rintro ⟨i,_|_⟩ <;> simp⟩
  let s : Pairing n := turn.toEmbedding.trans e
  let p : Equiv.Perm (Fin (n/2) × Bool) := Equiv.prodCongr (Equiv.refl (Fin (n/2))) (Equiv.swap false true)
  let f := Equiv.ofInjective s s.injective
  refine ⟨s,p.extendDomain f,?_,?_⟩
  · intro i
    have u := Equiv.Perm.extendDomain_apply_image p f (i,false)
    rw [show p (i,false) = (i,true) by simp [p]] at u
    exact u
  intro c q
  have hc := q.cost r
  rw [Fintype.card_fin] at hc
  have hm : (n:ℝ) ≤ 3*((n/2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3*(n/2))
  have hk : 3 ≤ ((n/2 : ℕ):ℝ) := by exact_mod_cast (by omega : 3 ≤ n/2)
  have hh : (r:ℝ) ≤ 24*c := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ((n/2 : ℕ):ℝ))
    have cost : ∑ i, M.height (e (i,false)) r (t (σ i)) ≤ (n:ℝ) * (4*c) := hc
    linarith [mul_le_mul_of_nonneg_right hm q.nonnegative]
  have l := log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ ((n/2 : ℕ):ℝ)^3 by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n/2:ℕ) by positivity)
      (show 0 ≤ ((n/2 : ℕ):ℝ)^2-3 by nlinarith)])
  rw [log_pow] at l
  push_cast at l
  linarith

end ShiftNet.Orders

#print axioms ShiftNet.Orders.pairing
#print axioms ShiftNet.Orders.hard_pairs
