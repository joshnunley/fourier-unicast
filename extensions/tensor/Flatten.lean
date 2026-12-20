import CoordinatesAdd

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open ShiftNet.Mixing
variable {V I A B : Type} [AddCommGroup A] {k p : ℕ}
variable {G : Links V} {s t : I → V} {c : ℝ}


def scalarize (D : Section A K k) (P : AddProgram A G s t c) :
    Program K G (s ∘ (Prod.fst : I × Fin k → I)) (t ∘ Prod.fst) (c*k) where
  E := P.E × Fin k
  tape := ⟨P.tape.send ∘ Prod.fst,P.tape.recv ∘ Prod.fst,P.tape.time ∘ Prod.fst,
    fun i => coord D (P.tape.value i.1) i.2⟩
  link i := P.link i.1
  ready i := by
    apply coord_local D (P.ready i.1)
    · rintro _ ⟨e,_,_,rfl⟩
      exact valid_event D P e
    rintro _ ⟨e,h,g,rfl⟩ j
    exact ⟨(e,j),h,g,rfl⟩
  decode i := by
    obtain ⟨i,a⟩ := i
    rw [← coord_read D i a]
    apply coord_local D (P.decode i)
    · rintro _ ⟨e,_,_,rfl⟩
      exact valid_event D P e
    rintro _ ⟨e,h,g,rfl⟩ j
    exact ⟨(e,j),h,g,rfl⟩
  cost := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right P.cost (by positivity)

variable {b : ℕ} {L : ℝ}

def addExchange (A : Type) [AddCommGroup A] (G : Links V) (b : ℕ) (c : ℝ) :=
  Nonempty (AddProgram A G (fun i : V × V × Fin b => i.1) (fun i => i.2.1) c)

theorem prime_exchange (D : Section A K k) (p : addExchange A G b c) :
    ExchangeCode K G (b*k) (c*k) := by
  obtain ⟨P⟩ := p
  let e : V × V × Fin (b*k) → (V × V × Fin b) × Fin k :=
    fun i => ((i.1,i.2.1,(finProdFinEquiv.symm i.2.2).1),(finProdFinEquiv.symm i.2.2).2)
  have inj : Function.Injective e := by
    rintro ⟨i,j,x⟩ ⟨u,v,y⟩ h
    simp only [e,Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2.1 (finProdFinEquiv.symm.injective
      (Prod.ext h.1.2.2 h.2)))
  exact ⟨(scalarize D P).restrict e inj⟩

variable [Fintype V]

def addCheap (A : Type) [AddCommGroup A] (G : Links V) (σ : Equiv.Perm V) (b : ℕ) (L : ℝ) :=
  Nonempty (AddProgram A G (fun x : V × Fin b => x.1) (fun x => σ x.1)
    ((b:ℝ)*Fintype.card V*L))

theorem prime_cheap (D : Section A K k) (σ : Equiv.Perm V) (p : addCheap A G σ b L) :
    Mixing.Cheap K G σ (b*k) L := by
  obtain ⟨P⟩ := p
  let e : V × Fin (b*k) → (V × Fin b) × Fin k :=
    fun i => ((i.1,(finProdFinEquiv.symm i.2).1),(finProdFinEquiv.symm i.2).2)
  have inj : Function.Injective e := by
    rintro ⟨i,x⟩ ⟨u,y⟩ h
    simp only [e,Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (finProdFinEquiv.symm.injective (Prod.ext h.1.2 h.2))
  refine ⟨((scalarize D P).restrict e inj).expand (fun _ => Subset.rfl) ?_⟩
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end ShiftNet.Width

#print axioms ShiftNet.Width.scalarize
#print axioms ShiftNet.Width.prime_exchange
#print axioms ShiftNet.Width.prime_cheap
