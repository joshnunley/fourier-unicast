import Digits
import Fourier

/-! The two small Fourier tables, with the inverse normalizations written in rational coordinates. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open QuadraticAlgebra

def half : Dyadic := ⟨1/2,1,1,by norm_num⟩
def third : Thirds := ⟨1/3,1,1,by norm_num⟩

def binaryTable (i j : Fin 2) : Dyadic :=
  if i = 0 ∨ j = 0 then 1 else -1

def ternaryTable (i j : Fin 3) : Eisenstein :=
  if i = 0 ∨ j = 0 then 1 else if i = j then ⟨0,1⟩ else ⟨-1,-1⟩

def two : Radix 2 Dyadic where
  χ := binaryTable
  norm := half
  add i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Subtype.ext <;> norm_num [binaryTable,half,Fin.neg_def,Fin.add_def,Fin.ext_iff]
  dual i j := by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> apply Subtype.ext <;> norm_num [binaryTable,half,Fin.neg_def,Fin.add_def,Fin.ext_iff] <;>
      change (1:ℚ) / 2 * 2 = 1 <;> norm_num

set_option maxHeartbeats 2000000 in
def three : Radix 3 Eisenstein where
  χ := ternaryTable
  norm := ⟨third,0⟩
  add i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> apply QuadraticAlgebra.ext <;> apply Subtype.ext <;> norm_num [ternaryTable,third,Fin.neg_def,Fin.add_def,Fin.ext_iff]
  dual i j := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> apply Subtype.ext <;> norm_num [ternaryTable,third,Fin.neg_def,Fin.add_def,Fin.ext_iff] <;>
      change (1:ℚ) / 3 * 3 = 1 <;> norm_num

end ShiftNet

#print axioms ShiftNet.half
#print axioms ShiftNet.third
#print axioms ShiftNet.binaryTable
#print axioms ShiftNet.ternaryTable
#print axioms ShiftNet.two
#print axioms ShiftNet.three
