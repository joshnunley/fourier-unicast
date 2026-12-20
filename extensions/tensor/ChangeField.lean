import Amalgamation

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]

open ShiftNet.Mixing
variable {B F : Type} [Field B] [Field F] {p : ℕ}

variable {V I : Type} [Fintype I] {G : Links V} {s t : I → V} {c L : ℝ}


def relift (f : B →+* F) (m : Message I B) : Message I F :=
  fun x => ∑ j, f (m (fun i => delta B i j)) * x j

theorem relift_read (f : B →+* F) (i : I) :
    relift f (readAt B i) = readAt F i := by
  funext x
  simp [relift,readAt,delta,apply_ite f,ite_mul]

theorem relift_local (f : B →+* F) {v : V} {a : Message I B}
    {p : V → Message I B → Prop} {q : V → Message I F → Prop}
    (h : Mixing.Local s p v a) (h' : ∀ b, p v b → q v (relift f b)) :
    Mixing.Local s q v (relift f a) := by
  induction h with
  | zero =>
    rw [show relift f (fun _ => 0) = 0 by ext; simp [relift]]
    exact .zero
  | source i hi => rw [relift_read]; exact .source _ hi
  | received he => exact .received (h' _ he)
  | @mix b a c d u v l r =>
    have e : relift f (fun x => c * b x + d * a x) =
        (fun x => f c * relift f b x + f d * relift f a x) := by
      funext x
      simp [relift,mul_sum,sum_add_distrib,add_mul,mul_assoc]
    rw [e]
    exact .mix _ _ l r

def change (f : B →+* F) (P : Program B G s t c) : Program F G s t c where
  E := P.E
  tape := ⟨P.tape.send,P.tape.recv,P.tape.time,fun e => relift f (P.tape.value e)⟩
  link := P.link
  ready i := by
    apply relift_local f (P.ready i)
    rintro _ ⟨e,h,a,rfl⟩
    exact ⟨e,h,a,rfl⟩
  decode i := by
    rw [← relift_read f i]
    apply relift_local f (P.decode i)
    rintro _ ⟨e,h,a,rfl⟩
    exact ⟨e,h,a,rfl⟩
  cost := P.cost

theorem feasible_map [Fintype V] (f : B →+* F) :
    feasible B G L ⊆ feasible F G L := by
  intro i h
  obtain ⟨b,hb,⟨P⟩⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,b,hb,⟨change f P⟩⟩

end ShiftNet.Width

#print axioms ShiftNet.Width.relift_read
#print axioms ShiftNet.Width.relift_local
#print axioms ShiftNet.Width.change
#print axioms ShiftNet.Width.feasible_map
