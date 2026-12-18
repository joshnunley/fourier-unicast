import Integral

/-! Clear denominators at the first derivation of each sent signal. Later requests reuse exactly that packet. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P J K : Type} [CommRing K] [Fintype J] {d : ℤ}
variable {N : Network V C} {m : Send V K C P}

namespace Coordinates
variable (D : Coordinates K J d)

def level (N : Network V C) (m : Send V K C P) (v : V) (s : Signal V K) :=
  if h : ∃ k, Indexed D N m k v s then Nat.find h else 0

lemma level_min {k : ℕ} {v : V} {s : Signal V K} (h : Indexed D N m k v s) :
    D.level N m v s ≤ k ∧ Indexed D N m (D.level N m v s) v s := by
  have hh : ∃ t, Indexed D N m t v s := ⟨_,h⟩
  rw [level,dif_pos hh]
  exact ⟨Nat.find_min' hh h,Nat.find_spec hh⟩

def formula (k : ℕ) (j : J) (s : Signal V K) : Formula V :=
  fun x => (d:ℚ)^k * D.eval j (s fun a b => (x a b:K))

def clear (N : Network V C) (m : Send V K C P) : Send V ℤ C (P × J) :=
  fun c v p x => integral (D.formula (D.level N m v (m c v p.1)) p.2 (m c v p.1) x)

lemma advance {k l : ℕ} {v : V} {s : Signal V K} {j : J}
    (h : Can N (D.clear N m) v (D.formula k j s)) (hle : k ≤ l) :
    Can N (D.clear N m) v (D.formula l j s) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
  refine (h.scale (d^b)).rewrite fun x => ?_
  simp only [formula, Int.cast_pow,pow_add]
  ring

lemma clear_signal {k : ℕ} {v : V} {s : Signal V K}
    (h : Indexed D N m k v s) (j : J) : Can N (D.clear N m) v (D.formula k j s) := by
  induction k using Nat.strong_induction_on generalizing s v j with
  | h k ih =>
    cases h with
    | start v w =>
      refine ((Can.of_known (Knows.start (N := N) (m := D.clear N m) v w)).scale
        (D.unit j)).rewrite fun x => ?_
      simp [formula,D.cast]
    | up h =>
      exact D.advance (ih _ (by omega) h j) (by omega)
    | plus hs ht =>
      have u := ih _ (by omega) hs j
      have v := ih _ (by omega) ht j
      refine ((u.plus v).scale d).rewrite fun x => ?_
      simp only [formula,D.add,pow_succ]
      ring
    | times a e M eq h =>
      have h₁ (i : J) := (ih _ (by omega) h i).scale (M j i)
      refine ((Can.sum _ h₁ univ).scale d).rewrite fun x => ?_
      rename_i k s
      let y := s fun a b => (x a b:K)
      simp only [formula,pow_add,pow_one]
      have ht := eq j y
      unfold y at ht
      rw [show ∀ z : ℚ, (d:ℚ)^k * (d:ℚ)^e * d * z =
        d * ((d:ℚ)^k * ((d:ℚ)^e * z)) by intro; ring,ht]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    | pass c v p h =>
      have hh := D.level_min h
      have hr := ih _ (Nat.lt_succ_of_le hh.1) hh.2 j
      exact D.advance (hr.transmit c (p,j) (fun _ => rfl)) (Nat.le_succ_of_le hh.1)

end Coordinates
end ShiftNet

#print axioms ShiftNet.Coordinates.level
#print axioms ShiftNet.Coordinates.level_min
#print axioms ShiftNet.Coordinates.formula
#print axioms ShiftNet.Coordinates.clear
#print axioms ShiftNet.Coordinates.advance
#print axioms ShiftNet.Coordinates.clear_signal
