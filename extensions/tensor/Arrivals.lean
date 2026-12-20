import Lift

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

variable {r t : J → V} {c : ℝ} (P : Program B G r t c)

theorem earlier (g : Bound G d) (a : P.E) (ha : P.tape.recv a = L.site s)
    (embed : P.E → S)
    (site : ∀ a, L.site (embed a) = P.tape.send a)
    (data : ∀ a, Z (embed a) = substitute φ X (P.tape.value a))
    (prior : L.clock (embed a) < L.clock s) :
    Ready G src L Z s (substitute φ X (P.tape.value a)) := by
  rw [← data a]
  apply Ready.state
  refine ⟨prior,?_⟩
  rw [site,← ha]
  rcases P.link a with h|h
  · exact mem_insert.mpr (.inl h)
  exact mem_insert.mpr (.inr (g.symm _ _ h))

theorem send_event (g : Bound G d) (embed : P.E → S)
    (site : ∀ a, L.site (embed a) = P.tape.send a)
    (data : ∀ a, Z (embed a) = substitute φ X (P.tape.value a))
    (order : ∀ b a, P.tape.time b < P.tape.time a →
      L.clock (embed b) < L.clock (embed a))
    (a : P.E) (start : ∀ j, r j = L.site (embed a) → Ready G src L Z (embed a) (X j)) :
    Ready G src L Z (embed a) (Z (embed a)) := by
  rw [data]
  apply substitute_ready φ X (r:=r) (past:=P.tape.before a) _ start
  · rintro _ ⟨b,h,eq,rfl⟩
    exact earlier φ X P g b eq embed site data (order b a h)
  rw [site]
  exact P.ready a

end ShiftNet.Width

#print axioms ShiftNet.Width.earlier
#print axioms ShiftNet.Width.send_event
