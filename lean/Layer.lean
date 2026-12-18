import Comparison
import Overlay

/-! One layer of the construction at a prescribed vertex count. It returns an integer multiple of every input symbol. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {G F A B J K : Type} [AddCommGroup G] [CommRing K]
  [Fintype G] [Fintype F] [Fintype A] [Fintype B] [Fintype J]
  {d : ℤ} {w n k : ℕ}

abbrev Panel := Option Port

def Layer (d : ℤ) (n w : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (N : Network (Fin n) Panel)
    (m : Send (Fin n) ℤ Panel P) (e : ℕ),
    Fintype.card P ≤ 40 * n * w ∧ Scaled N m (d^e)

lemma packet_count (G : Type) [Fintype G] (k : ℕ) :
    Fintype.card (Messages G k) = 4 * Fintype.card (Physical G k) * (k+2) := by
  rw [physical_size]
  simp [Messages,Packet,Lane,Local,Sites]
  ring

lemma layer_count (G J : Type) [Fintype G] [Fintype J]
    (small : Fintype.card J ≤ 2) (enough : k+2 ≤ w)
    (lo : Fintype.card (Physical G k) ≤ n) :
    Fintype.card (Groups.Extra (Fin n) (Messages G k × J)) ≤ 40 * n * w := by
  have h : Fintype.card (Messages G k) ≤ 4 * n * w := by
    rw [packet_count]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 lo) enough
  have h₁ := Nat.mul_le_mul h small
  have h₂ : n ≤ n * w := by simpa using Nat.mul_le_mul_left n (show 1 ≤ w by omega)
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod Bool Bool,
    Fintype.card_prod (Messages G k) J,Fintype.card_prod Bool (Fin n),
    Fintype.card_bool,Fintype.card_fin]
  nlinarith only [h₁,h₂]

theorem Transform.layer (T : Transform G F A B K) (D : Coordinates K J d)
    (small : Fintype.card J ≤ 2)
    (fits : Fintype.card A + Fintype.card F + Fintype.card B ≤ Fintype.card G * k)
    (enough : k+2 ≤ w)
    (lo : 2 * Fintype.card G * (k+2) ≤ n)
    (hi : n ≤ 2 * (2 * Fintype.card G * (k+2))) : Layer d n w := by
  obtain ⟨N,m,ok⟩ := T.stages.compile k fits
  obtain ⟨e,he⟩ := D.integer_code ok.1
  have l : Fintype.card (Physical G k) ≤ n := by rwa [physical_size]
  obtain ⟨g⟩ := groups_exist (V := Physical G k) (W := Fin n)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin,physical_size])
  exact ⟨Groups.Extra (Fin n) (Messages G k × J),inferInstance,
    g.enlarged N,g.tape (D.clear N m) (d^e),e,layer_count G J small enough l,
    g.enlarge N _ _ he⟩

end ShiftNet

#print axioms ShiftNet.Layer
#print axioms ShiftNet.packet_count
#print axioms ShiftNet.layer_count
#print axioms ShiftNet.Transform.layer
