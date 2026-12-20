import TensorInput3

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

abbrev Legs (R C D : Type) : Fin 3 → Type := ![R,C,D]

def atThree {E : Fin 3 → Sort*} (a : E 0) (b : E 1) (c : E 2) : ∀ i, E i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

instance sizeThree (R C D : Type) [Fintype R] [Fintype C] [Fintype D] (i : Fin 3) :
    Fintype (Legs R C D i) :=
  atThree (E:=fun j => Fintype (Legs R C D j)) (inferInstance : Fintype R)
    (inferInstance : Fintype C) (inferInstance : Fintype D) i

def coords (r : R) (a : C) (b : D) : ∀ i, Legs R C D i := atThree r a b

def coordinates (R C D : Type) : ((i : Fin 3) → Legs R C D i) ≃ R × C × D where
  toFun z := (z 0,z 1,z 2)
  invFun z := coords z.1 z.2.1 z.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def raw (T : R → C → D → K) : Raw (Fin 3) K where
  Leg := Legs R C D
  finiteLeg := sizeThree R C D
  coeff z := T (z 0) (z 1) (z 2)

abbrev Point (K : Type) [Field K] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)

theorem restrict_three {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    {T : R → C → D → K} {S : A → B → E → K}
    (X : R → A → K) (Y : C → B → K) (Z : D → E → K)
    (h : ∀ i j k, T i j k = ∑ a, ∑ b, ∑ e, S a b e * (X i a * Y j b * Z k e)) :
    (raw T).Restricts (raw S) := by
  let M := atThree (E:=fun i => Legs R C D i → Legs A B E i → K) X Y Z
  refine ⟨M,?_⟩
  intro z
  let _ : DecidableEq (Fin 3) := Classical.decEq _
  let f (p : ∀ i, Legs A B E i) := (raw S).coeff p * ∏ i, M i (z i) (p i)
  apply Eq.trans _ ((coordinates A B E).symm.sum_comp f)
  simp only [Fintype.sum_prod_type,f,Fin.prod_univ_three]
  exact h (z 0) (z 1) (z 2)

theorem raw_eq {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    {T : R → C → D → K} {S : A → B → E → K}
    (x : R ≃ A) (y : C ≃ B) (z : D ≃ E)
    (h : ∀ i j k, T i j k = S (x i) (y j) (z k)) :
    ofRaw (raw T) = ofRaw (raw S) := by
  let e := atThree (E:=fun i => Legs R C D i ≃ Legs A B E i) x y z
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun p => h (p 0) (p 1) (p 2))

theorem raw_product {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (T : R → C → D → K) (S : A → B → E → K) :
    ofRaw (raw (fun (i : R × A) (j : C × B) (k : D × E) =>
      T i.1 j.1 k.1 * S i.2 j.2 k.2)) = ofRaw (raw T) * ofRaw (raw S) := by
  let e := atThree (E:=fun i => Legs (R × A) (C × B) (D × E) i ≃
    ((raw T).mul (raw S)).Leg i) (Equiv.refl (R × A)) (Equiv.refl (C × B)) (Equiv.refl (D × E))
  rw [← ofRaw_mul]
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e (fun _ => rfl))

def delta (K : Type) [Field K] (i j : R) : K := if i = j then 1 else 0

theorem raw_delta (C : Type) [Fintype C] :
    ofRaw (raw (fun i j k : C => delta K i j * delta K j k)) =
      ofRaw (Raw.diagonal (Fin 3) K C) := by
  let e := atThree (E:=fun i => Legs C C C i ≃ C)
    (Equiv.refl C) (Equiv.refl C) (Equiv.refl C)
  refine ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro p
  let q := fun i => e i (p i)
  change delta K (q 0) (q 1) * delta K (q 1) (q 2) =
    (Raw.diagonal (Fin 3) K C).coeff q
  simp only [Raw.diagonal]
  rw [sum_eq_single (q 1)]
  · have he : q = (fun _ => q 1) ↔ q 0 = q 1 ∧ q 1 = q 2 := by
      constructor
      · intro h
        exact ⟨congrFun h 0,(congrFun h 2).symm⟩
      rintro ⟨a,b⟩
      funext i; fin_cases i
      · exact a
      · rfl
      exact b.symm
    simp only [he,delta]
    split_ifs <;> grind
  · intro a _ h
    split
    · rename_i eq
      exact (h (congrFun eq 1).symm).elim
    rfl
  simp

end ShiftNet.Width

#print axioms ShiftNet.Width.restrict_three
#print axioms ShiftNet.Width.raw_eq
#print axioms ShiftNet.Width.raw_product
#print axioms ShiftNet.Width.raw_delta
