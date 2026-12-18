import Coordinates
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Dyadic rationals and the Eisenstein ring with 3 inverted. The coordinate maps use one and two integers respectively. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open QuadraticAlgebra

def powers (d : ℤ) : Subring ℚ where
  carrier := {x | ∃ e : ℕ, ∃ n : ℤ, (d:ℚ)^e * x = n}
  one_mem' := ⟨0,1,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨e,n,h⟩
    exact ⟨e,-n,by rw [mul_neg,h,Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨e,n,h⟩ ⟨f,m,g⟩
    refine ⟨e+f,d^f * n + d^e * m,?_⟩
    push_cast
    rw [← h,← g,pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨e,n,h⟩ ⟨f,m,g⟩
    refine ⟨e+f,n*m,?_⟩
    rw [Int.cast_mul,← h,← g,pow_add]
    ring

lemma clears {d : ℤ} (x : powers d) : ∃ e : ℕ, ∃ n : ℤ, (d:ℚ)^e * (x:ℚ) = n := x.property

abbrev Dyadic := ↥(powers 2)
abbrev Thirds := ↥(powers 3)
abbrev Eisenstein := QuadraticAlgebra Thirds (-1) (-1)

def binaryCoordinates : Coordinates Dyadic Unit 2 where
  eval _ x := x.val
  add := by intros; rfl
  unit _ := 1
  main := ()
  recover := rfl
  cast := by intros; simp
  multiply a := by
    obtain ⟨e,n,h⟩ := clears a
    refine ⟨e,fun _ _ => n,fun _ x => ?_⟩
    rw [Fintype.sum_unique,Subring.coe_mul,← mul_assoc,h]

lemma joint (a b : Thirds) : ∃ e : ℕ, ∃ m n : ℤ,
    ((3:ℤ):ℚ)^e * (a:ℚ) = m ∧ ((3:ℤ):ℚ)^e * (b:ℚ) = n := by
  obtain ⟨e,m,h⟩ := clears a
  obtain ⟨f,n,g⟩ := clears b
  refine ⟨e+f,3^f*m,3^e*n,?_⟩
  norm_num at h g ⊢
  rw [pow_add,← h,← g]
  constructor <;> ring

def digit (j : Bool) (a : Eisenstein) : ℚ := if j then a.im.val else a.re.val

def ternaryCoordinates : Coordinates Eisenstein Bool 3 where
  eval := digit
  add := by intro j x y; cases j <;> rfl
  unit j := if j then 0 else 1
  main := false
  recover := rfl
  cast := by intro j x; cases j <;> simp [digit]
  multiply a := by
    obtain ⟨e,m,n,hm,hn⟩ := joint a.re a.im
    let M (i j : Bool) := if i then (if j then m-n else n) else (if j then -n else m)
    refine ⟨e,M,fun j x => ?_⟩
    norm_num at hm hn
    cases j <;> simp only [digit,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,
      re_mul,im_mul,Subring.coe_add,Subring.coe_mul,Subring.coe_neg,Subring.coe_one,M] <;>
      push_cast <;> rw [← hm,← hn] <;> ring

end ShiftNet

#print axioms ShiftNet.powers
#print axioms ShiftNet.clears
#print axioms ShiftNet.binaryCoordinates
#print axioms ShiftNet.joint
#print axioms ShiftNet.digit
#print axioms ShiftNet.ternaryCoordinates
