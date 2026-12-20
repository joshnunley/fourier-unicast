import Rows

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
variable {S I : Type} [Fintype S]
variable {A : Matrix S S K} {m p : ℕ}

open ShiftNet.Mixing
variable {V : Type} {G : Links V} {d : ℝ}

variable {L : Layout V S} {s : S} {Z : Matrix S I K} {src : I → V}
variable {y z : I → K}

variable {J B : Type} [Fintype J] [Field B]
variable (φ : B →+* K) (X : J → I → K)


/-- Evaluate a code on basis vectors, extend scalars and substitute arbitrary input rows. -/
def substitute (f : Message J B) : I → K :=
  fun i => ∑ j, φ (f (fun a => delta B a j)) * X j i

theorem substitute_read (j : J) : substitute φ X (readAt B j) = X j := by
  funext i
  simp [substitute,readAt,delta,apply_ite φ,ite_mul]

theorem substitute_mix (f g : Message J B) (a b : B) :
    substitute φ X (fun x => a * f x + b * g x) =
      φ a • substitute φ X f + φ b • substitute φ X g := by
  funext i
  simp [substitute,mul_sum,sum_add_distrib,add_mul,mul_assoc]

theorem substitute_ready {r : J → V} {past : V → Message J B → Prop} {f : Message J B}
    (h : Local r past (L.site s) f)
    (start : ∀ j, r j = L.site s → Ready G src L Z s (X j))
    (got : ∀ g, past (L.site s) g → Ready G src L Z s (substitute φ X g)) :
    Ready G src L Z s (substitute φ X f) := by
  generalize hv : L.site s = v at h
  induction h with
  | zero =>
    have e : substitute φ X (fun _ => 0) = 0 := by ext; simp [substitute]
    rw [e]
    exact .zero
  | source j hj =>
    rw [substitute_read]
    exact start j (hj.trans hv.symm)
  | received h => exact got _ (hv.symm ▸ h)
  | mix a b _ _ l r =>
    rw [substitute_mix]
    exact l.mix r _ _

theorem substitute_decode {r t : J → V} {c : ℝ} (P : Program B G r t c)
    (start : ∀ j, r j = L.site s → Ready G src L Z s (X j))
    (got : ∀ a, P.tape.recv a = L.site s →
      Ready G src L Z s (substitute φ X (P.tape.value a)))
    (j : J) (hj : t j = L.site s) : Ready G src L Z s (X j) := by
  rw [← substitute_read φ X j]
  apply substitute_ready φ X (hj ▸ P.decode j : Local r P.tape.after (L.site s) _) start
  rintro _ ⟨a,_,ha,rfl⟩
  exact got a ha

end ShiftNet.Width

#print axioms ShiftNet.Width.substitute_read
#print axioms ShiftNet.Width.substitute_mix
#print axioms ShiftNet.Width.substitute_ready
#print axioms ShiftNet.Width.substitute_decode
