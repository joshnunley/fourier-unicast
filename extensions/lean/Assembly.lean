import Packets
import FamilyEntropy


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


variable {A : Type} [Fintype A]

/-- How many symbols from each ordered pair of the left experiment
go on to each destination in the right experiment. The middle endpoint
can be moved by one permutation when the left demand is balanced. -/
structure Split (X Y Z : V → V → ℝ) (π : Equiv.Perm V) (w : V → V → V → ℝ) : Prop where
  left : ∀ i k, ∑ j, w i k j = X i k
  right : ∀ k j, ∑ i, w i k j = Y (π k) j
  endpts : ∀ i j, ∑ k, w i k j = Z i j
  local_or_unit : π = Equiv.refl V ∨ Balanced X

/-- A finite assembly instruction. The common integer scale is B.
A family instruction spends at most c B / |A| symbols per permutation
per source. A direct instruction uses at most N B transmissions, on
a directed support of in- and out-degree at most 3 / t. Each splice
uses at most one more permutation on the vertices. Each instruction
counts one stage, including an identity splice. -/
inductive Assembly (σ : A → Equiv.Perm V) (t c : ℝ) (B : ℕ) :
    ℕ → (V → V → ℝ) → Prop where
  | family {X} (use : ∀ i j, X i j ≤ c * marginal σ i j)
      (counts : ∀ i j, Packets B (X i j)) : Assembly σ t c B 1 X
  | direct {X} (small : Sparse X t) (vol : (∑ i, ∑ j, X i j) ≤ Fintype.card V)
      (counts : ∀ i j, Packets B (X i j)) : Assembly σ t c B 1 X
  | splice {p q X Y Z π w} (l : Assembly σ t c B p X) (r : Assembly σ t c B q Y)
      (eqn : Split X Y Z π w) (counts : ∀ i k j, Packets B (w i k j)) :
      Assembly σ t c B (p+q+1) Z

def Build (σ : A → Equiv.Perm V) (t c : ℝ) (p : ℕ) (X : V → V → ℝ) :=
  ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, d ∣ B → Assembly σ t c B p X

variable {X Y Z : V → V → ℝ} {σ : A → Equiv.Perm V} {t c : ℝ} {p q : ℕ}

theorem Build.family (u : ∀ i j, X i j ≤ c * marginal σ i j)
    (r : ∀ i j, Weight (X i j)) : Build σ t c 1 X := by
  obtain ⟨d,h,a⟩ := clear_pairs r
  exact ⟨d,h,fun B v => .family u (a B v)⟩

theorem Build.direct (s : Sparse X t) (u : (∑ i, ∑ j, X i j) ≤ Fintype.card V)
    (r : ∀ i j, Weight (X i j)) : Build σ t c 1 X := by
  obtain ⟨d,h,a⟩ := clear_pairs r
  exact ⟨d,h,fun B v => .direct s u (a B v)⟩

theorem Build.splice (l : Build σ t c p X) (r : Build σ t c q Y)
    {π : Equiv.Perm V} {w : V → V → V → ℝ} (s : Split X Y Z π w)
    (rat : ∀ i k j, Weight (w i k j)) : Build σ t c (p+q+1) Z := by
  obtain ⟨d,h,a⟩ := clear_triples rat
  obtain ⟨e,i,b⟩ := l
  obtain ⟨f,j,c'⟩ := r
  refine ⟨d*(e*f),by positivity,?_⟩
  intro B v
  have x := (dvd_mul_left (e*f) d).trans v
  exact .splice (b _ ((dvd_mul_right e f).trans x)) (c' _ ((dvd_mul_left f e).trans x))
    s (a _ ((dvd_mul_right d (e*f)).trans v))

theorem Split.reverse {w : V → V → V → ℝ} (s : Split X Y Z (Equiv.refl V) w) :
    Split (fun j k => Y k j) (fun k i => X i k) (fun j i => Z i j)
      (Equiv.refl V) (fun j k i => w i k j) :=
  ⟨fun j k => s.right k j,fun k i => s.left i k,fun j i => s.endpts i j,Or.inl rfl⟩

theorem Build.join (l : Build σ t c p X) (r : Build σ t c q Y)
    (x : Balanced X) (y : Balanced Y)
    (rx : ∀ i j, X i j ∈ rationals) (ry : ∀ i j, Y i j ∈ rationals)
    (π : Equiv.Perm V) : Build σ t c (p+q+1) (joined X Y π) := by
  apply l.splice r (π:=π) (w:=fun i k j => X i k * Y (π k) j)
  · refine ⟨?_,?_,fun _ _ => rfl,Or.inr x⟩
    · intro i k
      rw [← mul_sum,y.rows,mul_one]
    intro k j
    rw [← sum_mul,x.cols,one_mul]
  exact fun i k j => ⟨mul_nonneg (x.pos i k) (y.pos _ j),rationals.mul_mem (rx i k) (ry _ j)⟩

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Build.family
#print axioms ShiftNet.Mixing.Build.direct
#print axioms ShiftNet.Mixing.Build.splice
#print axioms ShiftNet.Mixing.Split.reverse
#print axioms ShiftNet.Mixing.Build.join
