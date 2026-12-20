import Additive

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


theorem local_sum {J : Type} [Fintype J] {v : V} {q : V → Message I K → Prop}
    (w : J → K) (f : J → Message I K) (hf : ∀ j, Mixing.Local s q v (f j)) :
    Mixing.Local s q v (fun x => ∑ j, w j * f j x) := by
  suffices ∀ S : Finset J, Mixing.Local s q v (fun x => ∑ j ∈ S, w j * f j x) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    simpa only [one_mul] using Mixing.Local.mix (w j) 1 (hf j) ih

variable (D : Section A K k)

theorem unpack (x : Fin k → K) : Function.invFun D.pack (D.pack x) = x :=
  Function.leftInverse_invFun D.injective x

theorem coord_add {f g : Message I A} (hf : valid D f) (hg : valid D g) (a : Fin k) :
    coord D (fun x => f x + g x) a = (fun x => coord D f a x + coord D g a x) := by
  funext x
  obtain ⟨u,hu⟩ := hf x
  obtain ⟨w,hw⟩ := hg x
  simp only [coord,hu,hw,← map_add,unpack D,Pi.add_apply]

theorem coord_map {f : Message I A} (hf : valid D f) (u : A →+ A)
    (a : Fin k) : ∃ w : Fin k → K,
      coord D (fun x => u (f x)) a = fun x => ∑ j, w j * coord D f j x := by
  obtain ⟨M,hM⟩ := D.stable u
  refine ⟨M a,?_⟩
  funext x
  obtain ⟨z,hz⟩ := hf x
  simp only [coord,hz,hM,unpack D]
  rfl

theorem coord_local {past : V → Message I A → Prop}
    {q : V → Message (I × Fin k) K → Prop} {v : V} {f : Message I A}
    (h : AddLocal s past v f) (good : ∀ g, past v g → valid D g)
    (arrive : ∀ g, past v g → ∀ a, q v (coord D g a)) (a : Fin k) :
    Mixing.Local (s ∘ Prod.fst) q v (coord D f a) := by
  induction h generalizing a with
  | zero =>
    have e : coord D (fun _ => 0 : Message I A) a = (fun _ => 0) := by
      funext x
      exact congrFun (show Function.invFun D.pack 0 = 0 by
        simpa using unpack D 0) a
    rw [e]
    exact .zero
  | source i h => rw [coord_read]; exact .source _ h
  | packet he => exact .received (arrive _ he a)
  | add l r x y =>
    rw [coord_add D (valid_local D l good) (valid_local D r good)]
    simpa only [one_mul] using Mixing.Local.mix 1 1 (x a) (y a)
  | apply u z ih =>
    obtain ⟨w,e⟩ := coord_map D (valid_local D z good) u a
    rw [e]
    exact local_sum _ _ ih

end ShiftNet.Width

#print axioms ShiftNet.Width.local_sum
#print axioms ShiftNet.Width.unpack
#print axioms ShiftNet.Width.coord_add
#print axioms ShiftNet.Width.coord_map
#print axioms ShiftNet.Width.coord_local
