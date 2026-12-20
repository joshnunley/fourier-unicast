import ExternalOnly

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Mixing
variable {V I K : Type} [CommRing K] {G : Links V} {s d : I → V} {c : ℝ}

namespace Program
variable (P : Program K G s d c) [Fintype V] {D : ℝ}

def uses (i j : V) := (univ.filter fun e : P.E => P.tape.send e = i ∧ P.tape.recv e = j).card

theorem outgoing (h : Bound G D) :
    (∑ i, ∑ j ∈ G i, P.uses i j) = Fintype.card P.Wire := by
  have count (i j) : P.uses i j =
      ∑ e : P.E, if P.tape.send e = i ∧ P.tape.recv e = j then 1 else 0 := by
    simp only [uses,sum_boole,Nat.cast_id]
  simp_rw [count]
  have swap (i : V) :
      (∑ j ∈ G i, ∑ e : P.E, if P.tape.send e = i ∧ P.tape.recv e = j then (1:ℕ) else 0)
      = ∑ e : P.E, ∑ j ∈ G i, if P.tape.send e = i ∧ P.tape.recv e = j then 1 else 0 :=
    sum_comm
  simp_rw [swap]
  rw [sum_comm]
  have card : Fintype.card P.Wire =
      ∑ e : P.E, if P.tape.send e ≠ P.tape.recv e then 1 else 0 := by
    simp only [Wire,Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [card]
  refine sum_congr rfl (fun e _ => ?_)
  rw [sum_eq_single (P.tape.send e)]
  · by_cases eq : P.tape.send e = P.tape.recv e
    · simp [eq,h.simple]
    · have link := (P.link e).resolve_left eq
      simp [eq,link]
  · intro v _ hv
    simp [Ne.symm hv]
  simp

theorem capacity_cost (h : Bound G D) {B : ℝ} (hb : 0 ≤ B)
    (cap : ∀ i j, j ∈ G i → ((P.uses i j:ℝ) + P.uses j i) ≤ B) :
    2*(Fintype.card P.Wire:ℝ) ≤ Fintype.card V * D * B := by
  have rev : (∑ i, ∑ j ∈ G i, P.uses j i) = ∑ i, ∑ j ∈ G i, P.uses i j := by
    have fl (i : V) : G i = univ.filter (fun j => j ∈ G i) := by ext; simp
    conv_lhs =>
      arg 2
      ext i
      rw [fl i,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [fl i,sum_filter]
    simp_rw [show ∀ j, i ∈ G j ↔ j ∈ G i from fun j => ⟨h.symm j i,h.symm i j⟩]
  have a : (∑ i, ∑ j ∈ G i, ((P.uses i j:ℝ) + P.uses j i)) ≤ ∑ _i : V, D * B := by
    refine sum_le_sum (fun i _ => ?_)
    apply (sum_le_sum (s:=G i) (fun j hj => cap i j hj)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.degree i) hb
  simp only [sum_add_distrib,← Nat.cast_sum] at a
  rw [rev,P.outgoing h,sum_const,card_univ,nsmul_eq_mul] at a
  simpa only [two_mul,mul_assoc] using a

end Program
end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.Program.outgoing
#print axioms ShiftNet.Mixing.Program.capacity_cost
