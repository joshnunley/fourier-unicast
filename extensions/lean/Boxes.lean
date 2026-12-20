import Allocate
import Mathlib.Data.Fintype.Prod

noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V I J K : Type} [CommRing K]

variable [Fintype V] {A : Type} [Fintype A] {G : Links V} {k : ℕ} {L : ℝ}

/-- A separate scalar-linear schedule for each permutation. Its
normalized cost is total sends divided by the number of inputs. -/
def Cheap (K : Type) [CommRing K] (G : Links V) (π : Equiv.Perm V) (b : ℕ) (L : ℝ) :=
  Nonempty (Program K G (fun x : V × Fin b => x.1) (fun x => π x.1)
    ((b:ℝ) * Fintype.card V * L))

abbrev Box (V : Type) (b k : ℕ) := Σ _ : Fin (k/b), V × Fin b

theorem Cheap.blocks {π : Equiv.Perm V} {b : ℕ} (p : Cheap K G π b L) (d : b ∣ k) :
    Nonempty (Program K G (fun x : Box V b k => x.2.1)
      (fun x => π x.2.1) ((k:ℝ)*Fintype.card V*L)) := by
  obtain ⟨P⟩ := p
  have u := Program.parallel (M:=fun _ : Fin (k/b) => V × Fin b)
    (l:=fun _ x => x.1) (r:=fun _ x => π x.1)
    (c:=fun _ => (b:ℝ)*Fintype.card V*L) (fun _ => P)
  apply Nonempty.intro
  refine u.expand (fun _ => Subset.rfl) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel d]

theorem box_slots (π : Equiv.Perm V) {b : ℕ} (d : b ∣ k) (i j : V) :
    slots (fun x : Box V b k => x.2.1) (fun x => π x.2.1) i j =
      k * (if π i = j then 1 else 0) := by
  have h : (∑ x : V × Fin b, if x.1 = i ∧ π x.1 = j then (1:ℕ) else 0) =
      b * (if π i = j then 1 else 0) := by
    rw [Fintype.sum_prod_type,sum_eq_single i]
    · simp
    · intro u _ e
      simp [e]
    simp
  unfold slots
  rw [Fintype.sum_sigma]
  change (∑ _ : Fin (k/b), ∑ x : V × Fin b, if x.1 = i ∧ π x.1 = j then (1:ℕ) else 0) = _
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc,Nat.div_mul_cancel d]

theorem boxes {σ : A → Equiv.Perm V} {blocks : A → ℕ} {D : V → V → ℕ}
    (p : ∀ a, Cheap K G (σ a) (blocks a) L) (d : ∀ a, blocks a ∣ k)
    (room : ∀ i j, D i j ≤ k * (∑ a, if σ a i = j then 1 else 0)) :
    All K G D ((k:ℝ)*Fintype.card A*Fintype.card V*L) := by
  let q := fun a => Classical.choice ((p a).blocks (d a))
  let Q := Program.parallel (M:=fun a => Box V (blocks a) k)
    (l:=fun _ x => x.2.1) (r:=fun a x => σ a x.2.1)
    (c:=fun _ => (k:ℝ)*Fintype.card V*L) q
  have h : (∑ _ : A, (k:ℝ)*Fintype.card V*L) ≤ (k:ℝ)*Fintype.card A*Fintype.card V*L := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  apply serve (Q.expand (fun _ => Subset.rfl) h)
  intro i j
  apply (room i j).trans
  unfold slots
  rw [Fintype.sum_sigma,mul_sum]
  exact sum_le_sum fun a _ => (box_slots (σ a) (d a) i j).ge

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Cheap.blocks
#print axioms ShiftNet.Mixing.box_slots
#print axioms ShiftNet.Mixing.boxes
