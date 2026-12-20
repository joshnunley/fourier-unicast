import Compose
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

def slots [Fintype I] (s d : I → V) (i j : V) :=
  ∑ x, if s x = i ∧ d x = j then (1:ℕ) else 0

variable [Fintype I] [Fintype J] {s d : I → V} {u v : J → V}

theorem slots_card (s d : I → V) (i j : V) :
    slots s d i j = Fintype.card {x // s x = i ∧ d x = j} := by
  simp only [slots,sum_boole,Fintype.card_subtype,Nat.cast_id]

/-- A slot count inequality for each ordered pair gives a global
coordinate injection respecting both endpoints. -/
theorem allocate (h : ∀ i j, slots u v i j ≤ slots s d i j) :
    ∃ f : J → I, Function.Injective f ∧ s ∘ f = u ∧ d ∘ f = v := by
  simp only [slots_card] at h
  let e := fun i j => Classical.choice (Function.Embedding.nonempty_of_card_le (h i j))
  let f (x : J) := (e (u x) (v x) ⟨x,rfl,rfl⟩).val
  have endpt (x) : s (f x) = u x ∧ d (f x) = v x := (e _ _ ⟨x,rfl,rfl⟩).property
  refine ⟨f,?_,funext (fun x => (endpt x).1),funext (fun x => (endpt x).2)⟩
  intro x y eq
  have sx : u x = u y := (endpt x).1.symm.trans ((congrArg s eq).trans (endpt y).1)
  have dx : v x = v y := (endpt x).2.symm.trans ((congrArg d eq).trans (endpt y).2)
  have same (a b : V) (x : J) (p : u x = a ∧ v x = b) :
      (e a b ⟨x,p⟩).val = f x := by
    rcases p with ⟨rfl,rfl⟩
    rfl
  have he : e (u y) (v y) ⟨x,sx,dx⟩ = e (u y) (v y) ⟨y,rfl,rfl⟩ :=
    Subtype.ext ((same _ _ x ⟨sx,dx⟩).trans eq)
  exact congrArg Subtype.val ((e _ _).injective he)

variable {G : Links V} {c : ℝ}

theorem Program.allocate (p : Program K G s d c)
    (h : ∀ i j, slots u v i j ≤ slots s d i j) : Nonempty (Program K G u v c) := by
  obtain ⟨f,hf,us,vd⟩ := ShiftNet.Mixing.allocate h
  rw [← us,← vd]
  exact ⟨p.restrict f hf⟩

abbrev PairSlots (D : V → V → ℕ) := Σ i : V, Σ j : V, Fin (D i j)

def All (K : Type) [CommRing K] (G : Links V) (D : V → V → ℕ) (c : ℝ) :=
  Nonempty (Program K G (fun x : PairSlots D => x.1) (fun x => x.2.1) c)

variable [Fintype V]

theorem pair_slots (D : V → V → ℕ) (i j : V) :
    slots (fun x : PairSlots D => x.1) (fun x => x.2.1) i j = D i j := by
  have h (x y : V) : (∑ _z : Fin (D x y), if x = i ∧ y = j then (1:ℕ) else 0) =
      if x = i then if y = j then D x y else 0 else 0 := by
    by_cases a : x = i <;> by_cases b : y = j <;> simp [a,b]
  simp only [slots,Fintype.sum_sigma,h]
  rw [sum_eq_single i]
  · simp
  · intro x _ hx
    simp [hx]
  simp

theorem serve {D : V → V → ℕ} (p : Program K G s d c)
    (h : ∀ i j, D i j ≤ slots s d i j) : All K G D c := by
  apply p.allocate
  intro i j
  rw [pair_slots]
  exact h i j

theorem All.assign {D : V → V → ℕ} (p : All K G D c)
    (h : ∀ i j, slots s d i j ≤ D i j) : Nonempty (Program K G s d c) := by
  obtain ⟨a⟩ := p
  apply a.allocate
  intro i j
  rw [pair_slots]
  exact h i j

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.slots_card
#print axioms ShiftNet.Mixing.allocate
#print axioms ShiftNet.Mixing.Program.allocate
#print axioms ShiftNet.Mixing.pair_slots
#print axioms ShiftNet.Mixing.serve
#print axioms ShiftNet.Mixing.All.assign
