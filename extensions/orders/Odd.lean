import Cover
import Mathlib.Data.Fintype.Option

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


variable [Fintype Y] (A : Cover N Y L) (v₀ : V) (l₀ : L)

def oddHost (A : Cover N Y L) (v₀ : V) : Option Y → V
  | none => v₀
  | some y => A.host y

def oddCover : Cover N (Option Y) (Option L) where
  host := oddHost A v₀
  ring := rings _
  mate := Equiv.optionCongr A.mate
  invol := by rintro (_|y); exact rfl; exact congrArg some (A.invol y)
  port v c := some (A.port v c)
  here := A.here
  there := A.there
  label := Option.map A.label
  seat v
    | none => if v = v₀ then none else some (A.seat v l₀)
    | some i => some (A.seat v i)
  atHost := by
    rintro v (_|i)
    · by_cases h : v = v₀ <;> simp [oddHost,h,A.atHost]
    exact A.atHost _ _
  restore := by
    rintro (_|y)
    · simp [oddHost]
    exact congrArg some (A.restore y)

end ShiftNet.Orders

#print axioms ShiftNet.Orders.oddCover
