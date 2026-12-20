import Transport
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


/-- After multiplying by B, this weight is a nonnegative count. -/
def Packets (B : ℕ) (x : ℝ) := ∃ k : ℕ, (B : ℝ) * x = k

/-- A nonnegative rational weight. -/
def Weight (x : ℝ) := 0 ≤ x ∧ x ∈ rationals

theorem Weight.mul {x y : ℝ} (a : Weight x) (b : Weight y) : Weight (x*y) :=
  ⟨mul_nonneg a.1 b.1,rationals.mul_mem a.2 b.2⟩

theorem Weight.div {x y : ℝ} (a : Weight x) (b : Weight y) : Weight (x/y) :=
  ⟨div_nonneg a.1 b.1,rationals.div_mem a.2 b.2⟩

theorem Weight.clear {x : ℝ} (p : Weight x) :
    ∃ d : ℕ, 0 < d ∧ ∀ B, d ∣ B → Packets B x := by
  obtain ⟨q,eq⟩ := RingHom.mem_fieldRange.mp p.2
  change (q : ℝ) = x at eq
  have z := Rat.num_nonneg.mpr (Rat.cast_nonneg (K:=ℝ) |>.mp (eq.trans_ge p.1))
  refine ⟨q.den,q.den_pos,?_⟩
  rintro _ ⟨k,rfl⟩
  refine ⟨q.num.toNat * k,?_⟩
  have u : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← eq,Rat.cast_def,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast q.num.toNat,Int.toNat_of_nonneg z]
  field_simp

theorem clear_weights {I : Type} [Fintype I] {f : I → ℝ} (p : ∀ i, Weight (f i)) :
    ∃ d : ℕ, 0 < d ∧ ∀ B, d ∣ B → ∀ i, Packets B (f i) := by
  choose d hd q using fun i => (p i).clear
  refine ⟨∏ i, d i,prod_pos (fun i _ => hd i),?_⟩
  intro B h i
  exact q i B ((dvd_prod_of_mem d (mem_univ i)).trans h)

theorem clear_pairs {X : V → V → ℝ} (p : ∀ i j, Weight (X i j)) :
    ∃ d : ℕ, 0 < d ∧ ∀ B, d ∣ B → ∀ i j, Packets B (X i j) := by
  obtain ⟨d,u,q⟩ := clear_weights (f:=fun z : V × V => X z.1 z.2) fun z => p _ _
  exact ⟨d,u,fun B h i j => q B h (i,j)⟩

theorem clear_triples {X : V → V → V → ℝ} (p : ∀ i j k, Weight (X i j k)) :
    ∃ d : ℕ, 0 < d ∧ ∀ B, d ∣ B → ∀ i j k, Packets B (X i j k) := by
  obtain ⟨d,u,q⟩ := clear_weights (f:=fun z : V × V × V => X z.1 z.2.1 z.2.2)
    fun z => p _ _ _
  exact ⟨d,u,fun B h i j k => q B h (i,j,k)⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Weight.mul
#print axioms ShiftNet.Mixing.Weight.div
#print axioms ShiftNet.Mixing.Weight.clear
#print axioms ShiftNet.Mixing.clear_weights
#print axioms ShiftNet.Mixing.clear_pairs
#print axioms ShiftNet.Mixing.clear_triples
