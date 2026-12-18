import Coordinates

/-! A rational formula can be used locally when a known integral signal evaluates to it. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P J : Type} {N : Network V C} {a : Send V ℤ C P} {v : V}

abbrev Formula (V : Type) := (V → V → ℤ) → ℚ

def Can (N : Network V C) (a : Send V ℤ C P) (v : V) (s : Formula V) :=
  ∃ u : Signal V ℤ, Knows N a v u ∧ ∀ x, (u x : ℚ) = s x

namespace Can
variable {s t : Formula V}

lemma of_known {u : Signal V ℤ} (h : Knows N a v u) : Can N a v (fun x => (u x:ℚ)) :=
  ⟨u,h,fun _ => rfl⟩

lemma read {u : Signal V ℤ} (h : Can N a v s) (eq : ∀ x, s x = (u x:ℚ)) : Knows N a v u := by
  obtain ⟨t,ht,he⟩ := h
  have e : t = u := funext fun x => Int.cast_injective (he x |>.trans (eq x))
  exact e ▸ ht

lemma rewrite (h : Can N a v s) (eq : ∀ x, s x = t x) : Can N a v t := funext eq ▸ h

lemma scale (h : Can N a v s) (b : ℤ) : Can N a v (fun x => (b:ℚ) * s x) := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨_,Knows.mix b 0 hu hu,fun x => by simp [e]⟩

lemma plus (h : Can N a v s) (g : Can N a v t) : Can N a v (fun x => s x + t x) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨w,hw,f⟩ := g
  exact ⟨_,Knows.mix 1 1 hu hw,fun x => by simp [e,f]⟩

lemma sum (s : J → Formula V) (h : ∀ j, Can N a v (s j)) (U : Finset J) :
    Can N a v (fun x => ∑ j ∈ U, s j x) := by
  induction U using Finset.induction_on with
  | empty => simpa using of_known (Knows.zero (N := N) (m := a) v)
  | insert j U hn ih => simpa [sum_insert hn] using (h j).plus ih

end Can

def integral (z : ℚ) : ℤ := Function.invFun (Int.cast : ℤ → ℚ) z

lemma recover_integral (z : ℤ) : integral (z:ℚ) = z :=
  Function.leftInverse_invFun Int.cast_injective z

lemma Can.transmit {s : Formula V} (h : Can N a v s) (c : C) (p : P)
    (eq : ∀ x, a c v p x = integral (s x)) : Can N a (N.link c v) s := by
  obtain ⟨u,hu,he⟩ := h
  have heq : a c v p = u := funext fun x => by rw [eq,← he,recover_integral]
  exact ⟨a c v p,Knows.pass c v p (by rw [heq]; exact hu),by rw [heq]; exact he⟩

end ShiftNet

#print axioms ShiftNet.Can
#print axioms ShiftNet.Can.of_known
#print axioms ShiftNet.Can.read
#print axioms ShiftNet.Can.rewrite
#print axioms ShiftNet.Can.scale
#print axioms ShiftNet.Can.plus
#print axioms ShiftNet.Can.sum
#print axioms ShiftNet.integral
#print axioms ShiftNet.recover_integral
#print axioms ShiftNet.Can.transmit
