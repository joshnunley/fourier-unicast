import Book

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}

open ShiftNet.Mixing
variable [Fintype V] [Fintype C] [Fintype P] {m : Send V ℤ C P}


variable (K : Type) [CommRing K] (S : Schedule N m)

def one : Program K (links N) (fun i : V × V × Fin 1 => i.1)
    (fun i => i.2.1) (Fintype.card (Event V C P) : ℝ) :=
  (program K S).restrict (fun i : V × V × Fin 1 => (i.1,i.2.1))
    (by rintro ⟨v,w,x⟩ ⟨v',w',x'⟩; simp [Subsingleton.elim x x'])

def permute (p : Equiv.Perm V) :
    Program K (links N) (fun i : V × Fin (Fintype.card V) => i.1)
      (fun i => p i.1) (Fintype.card (Event V C P) + (Fintype.card (Event V C P):ℝ)) :=
  let E := (Fintype.equivFin V).symm
  let U := program K S
  let Q := U.restrict (fun i : V × Fin (Fintype.card V) => (i.1,E i.2))
    (by rintro ⟨v,w⟩ ⟨v',w'⟩; simp)
  let T := U.restrict (fun i : V × Fin (Fintype.card V) => (E i.2,p i.1))
    (by rintro ⟨v,w⟩ ⟨v',w'⟩; simp [and_comm])
  Q.serial T

variable {n : ℕ} {M : Network (Fin n) Bool}

theorem bounded (h : Shape M) : Bound (links M) 3 := by
  refine ⟨?_,?_,fun i => by exact_mod_cast h.1 i⟩
  · intro i j hij
    obtain ⟨e,b,g⟩ := M.mem_neighbors.mp hij
    exact M.mem_neighbors.mpr ⟨e.symm,b,g.symm⟩
  intro i hi
  exact (M.mem_neighbors.mp hi).1 rfl

theorem charge {L : ℝ} (big : 1 ≤ n)
    (cap : ∀ i j, (M.load P i j : ℝ) ≤ L) :
    (Fintype.card (Event (Fin n) Bool P) : ℝ) ≤ 2*n*L := by
  let v : Fin n := ⟨0,big⟩
  have hp : Fintype.card P ≤ M.load P v (M.link false v) := by
    unfold Network.load
    apply Nat.le_mul_of_pos_left
    apply Nat.add_pos_left
    exact card_pos.mpr ⟨false,by simp⟩
  have hp' := (Nat.cast_le.mpr hp).trans (cap _ _)
  simp only [Event,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hp' (by positivity)


def Upper (M : Network (Fin n) Bool) (a D : ℝ) :=
  Bound (links M) 3 ∧ ∀ (K : Type) [CommRing K],
    ExchangeCode K (links M) 1 (2*D*n^2*(Real.log n)^a) ∧
    ∀ p : Equiv.Perm (Fin n), Cheap K (links M) p n (4*D*(Real.log n)^a)

theorem convert_schedule {a D : ℝ} (big : 1 ≤ n) (shape : Shape M)
    (h : Advantage M a D) : Upper M a D := by
  obtain ⟨⟨Q,qf,u,⟨T⟩,cap⟩,_⟩ := h
  simp only [Fintype.card_fin] at cap
  have hl := charge big cap
  refine ⟨bounded shape,?_⟩
  intro R _
  refine ⟨⟨(one R T).expand (fun _ => Subset.rfl) (by linarith)⟩,?_⟩
  intro p
  have cheap : Cheap R (links M) p (Fintype.card (Fin n)) (4*D*(Real.log n)^a) := by
    refine ⟨(permute R T p).expand (fun _ => Subset.rfl) ?_⟩
    rw [Fintype.card_fin]
    linarith
  rwa [Fintype.card_fin] at cheap

end ShiftNet.Orders

#print axioms ShiftNet.Orders.one
#print axioms ShiftNet.Orders.permute
#print axioms ShiftNet.Orders.bounded
#print axioms ShiftNet.Orders.charge
#print axioms ShiftNet.Orders.Upper
#print axioms ShiftNet.Orders.convert_schedule
