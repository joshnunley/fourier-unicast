import Residues

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
variable {V C P : Type} [Fintype V] [Fintype C] [Fintype P] {N : Network V C}
variable {m : Send V ℤ C P} {q r : ℕ}

variable {E U : Type} [Fintype E]

/-- r sequential calls per block, one new block every q*r ticks.
The startup cost does not grow with the number of blocks. -/
structure Calendar (resource : E → U) (rank : E → ℕ) (r q : ℕ) where
  tick : ℕ → Fin r → E → ℕ
  startup : ℕ
  step : ∀ b i e, tick (b+1) i e = tick b i e + q*r
  clear : ∀ {b d i j e f}, resource e = resource f →
    tick b i e = tick d j f → b = d ∧ i = j ∧ e = f
  earlier : ∀ b i e f, rank e < rank f → tick b i e < tick b i f
  phase : ∀ b i j e f, i < j → tick b i e < tick b j f
  finish : ∀ blocks b, b < blocks → ∀ i e, tick b i e < startup + q*r*blocks

private theorem split_tick {d x y u v : ℕ} (hd : 0 < d) (hu : u < d) (hv : v < d)
    (eq : d*x + u = d*y + v) : x = y ∧ u = v := by
  have h := congrArg (fun n => n/d) eq
  simp only [Nat.mul_add_div hd,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv,add_zero] at h
  exact ⟨h,Nat.add_left_cancel (h ▸ eq : d*y + u = d*y + v)⟩

private theorem offset_lt {d x y u v : ℕ} (hu : u < d) (h : x < y) :
    d*x + u < d*y + v := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left hu (d*x))
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left d h).trans (Nat.le_add_right _ _)

theorem pipeline {resource : E → U} (rank : E → ℕ) (hq : 0 < q) (hr : 0 < r)
    (a : E → Fin q) (sep : ∀ e f, resource e = resource f → a e = a f → e = f) :
    Nonempty (Calendar resource rank r q) := by
  let H := (univ.sup rank) + 1
  have height (e) : rank e < H := Nat.lt_succ_of_le (le_sup (mem_univ e))
  let level (i : Fin r) (e : E) := H*i.val + rank e
  let t (b : ℕ) (i : Fin r) (e : E) := q * (r * (level i e + b) + i.val) + (a e).val
  refine ⟨⟨t,q*r*(H*r),?_,?_,?_,?_,?_⟩⟩
  · intro b i e
    unfold t
    ring
  · intro b d i j e f same eq
    obtain ⟨z,u⟩ := split_tick hq (a e).isLt (a f).isLt eq
    obtain ⟨y,v⟩ := split_tick hr i.isLt j.isLt z
    have ei := Fin.ext v
    have ef := sep e f same (Fin.ext u)
    subst j f
    exact ⟨Nat.add_left_cancel y,rfl,rfl⟩
  · intro b i e f lt
    apply offset_lt (a e).isLt
    apply offset_lt i.isLt
    exact Nat.add_lt_add_right (Nat.add_lt_add_left lt _) _
  · intro b i j e f lt
    apply offset_lt (a e).isLt
    apply offset_lt i.isLt
    exact Nat.add_lt_add_right (offset_lt (height e) lt) _
  intro B b lt i e
  have hl : level i e < H*r := by
    apply lt_of_lt_of_le (Nat.add_lt_add_left (height e) (H*i.val))
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  rw [← Nat.mul_add,Nat.mul_assoc,← Nat.add_zero (q * _)]
  apply offset_lt (a e).isLt
  rw [← Nat.add_zero (r * (H*r + B))]
  exact offset_lt i.isLt (Nat.add_lt_add hl lt)

end ShiftNet.Orders

#print axioms ShiftNet.Orders.Calendar
#print axioms ShiftNet.Orders.pipeline
