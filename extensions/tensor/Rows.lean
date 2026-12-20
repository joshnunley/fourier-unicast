import Space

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


/-- Coefficients already at a vertex can be supplied by its original inputs. -/
def Ready (G : Links V) (src : I → V) (L : Layout V S) (Z : Matrix S I K) (s : S)
    (z : I → K) : Prop :=
  ∃ a : S → K, (∀ t, a t ≠ 0 → allowed G L s t) ∧
    ∀ i, src i ≠ L.site s → z i = ∑ t, a t * Z t i

theorem Ready.zero : Ready G src L Z s 0 := by
  exact ⟨0,by simp,by simp⟩

theorem Ready.input (i : I) (hi : src i = L.site s) : Ready G src L Z s (delta K i) := by
  refine ⟨0,by simp,?_⟩
  intro j hj
  have h : i ≠ j := fun e => hj (e ▸ hi)
  simp [delta,h]

theorem Ready.state (t : S) (h : allowed G L s t) : Ready G src L Z s (Z t) := by
  refine ⟨delta K t,?_,?_⟩
  · intro u hu
    by_cases he : t = u
    · exact he ▸ h
    simp [delta,he] at hu
  intro j _
  simp [delta,ite_mul]

theorem Ready.mix (h : Ready G src L Z s y) (j : Ready G src L Z s z) (a b : K) :
    Ready G src L Z s (a • y + b • z) := by
  obtain ⟨c,hc,ec⟩ := h
  obtain ⟨u,hu,eu⟩ := j
  refine ⟨fun t => a*c t + b*u t,?_,?_⟩
  · intro t hv
    by_contra hh
    exact hv (by simp [not_ne_iff.mp (mt (hc t) hh),not_ne_iff.mp (mt (hu t) hh)])
  intro i hi
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ec i hi,eu i hi,mul_sum,
    add_mul,sum_add_distrib,mul_assoc]

theorem Ready.total {J : Type} [Fintype J] (w : J → K) (f : J → I → K)
    (h : ∀ j, Ready G src L Z s (f j)) : Ready G src L Z s (∑ j, w j • f j) := by
  suffices ∀ t : Finset J, Ready G src L Z s (∑ j ∈ t, w j • f j) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Ready.zero (G:=G) (src:=src) (L:=L) (Z:=Z) (s:=s))
  | @insert j t hj ih =>
    rw [sum_insert hj]
    simpa only [one_smul] using (h j).mix ih (w j) 1

omit [Fintype R] [Fintype W] in
theorem equations {e : R ↪ V} {Y : Matrix S (R × W) K}
    (h : ∀ s, Ready G (fun i => e i.1) L Y s (Y s)) :
    ∃ A E, Equations e G L A E Y := by
  unfold Ready at h
  choose a ha he using h
  let A := Matrix.of a
  refine ⟨A,Y-A*Y,?_,ha,?_⟩
  · rw [sub_add_cancel]
  intro s i hi
  by_contra hn
  exact hi (sub_eq_zero.mpr (he s i hn))

end ShiftNet.Width

#print axioms ShiftNet.Width.Ready.zero
#print axioms ShiftNet.Width.Ready.input
#print axioms ShiftNet.Width.Ready.state
#print axioms ShiftNet.Width.Ready.mix
#print axioms ShiftNet.Width.Ready.total
#print axioms ShiftNet.Width.equations
