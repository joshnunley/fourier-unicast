import Reach

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
variable {S I : Type} [Fintype S] [DecidableEq S]
variable {A : Matrix S S K} {m p : ℕ}

open ShiftNet.Mixing
variable {V : Type} {G : Links V} {d : ℝ}


def nearby (e : R ↪ V) (G : Links V) (p : ℕ) (r : R) :=
  univ.filter (fun j => e j ∈ reach G p (e r))

theorem nearby_size (e : R ↪ V) (g : Bound G d) (hd : 0 ≤ d) (p : ℕ) (r : R) :
    ((nearby e G p r).card : ℝ) ≤ (d+1)^p := by
  have f : ((nearby e G p r).image e) ⊆ reach G p (e r) := by
    rintro _ h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp a).2
  have h := card_le_card f
  rw [card_image_of_injective _ e.injective] at h
  exact le_trans (by exact_mod_cast h) (reach_size g hd _ _)

structure Layout (V S : Type) where
  site : S → V
  clock : S → ℕ

def allowed (G : Links V) (L : Layout V S) (s t : S) :=
  L.clock t < L.clock s ∧ L.site t ∈ around G (L.site s)

structure Equations (e : R ↪ V) (G : Links V) (L : Layout V S)
    (A : Matrix S S K) (E Z : Matrix S (R × W) K) : Prop where
  eq : Z = E + A * Z
  prev : ∀ s t, A s t ≠ 0 → allowed G L s t
  init : ∀ s i, E s i ≠ 0 → e i.1 = L.site s

variable {E Z : Matrix S (R × W) K} {L : Layout V S} {e : R ↪ V}

omit [Fintype R] [Fintype W] in
theorem Equations.path (h : Equations e G L A E Z) (s : S) (i : R × W) (k : ℕ)
    (hn : (A^k * E) s i ≠ 0) : e i.1 ∈ reach G k (L.site s) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero,Matrix.one_mul] at hn
    simpa only [reach,mem_singleton] using h.init s i hn
  | succ k ih =>
    rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply] at hn
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hn
    rw [reach]
    exact mem_biUnion.mpr ⟨L.site t,(h.prev s t (left_ne_zero_of_mul ht)).2,
      ih t (right_ne_zero_of_mul ht)⟩

omit [Fintype W] in
theorem Equations.ball (h : Equations e G L A E Z) (p : ℕ) (q : R × W → S)
    (hq : ∀ j, L.site (q j) = e j.1) : localized A E q p (nearby e G p) := by
  intro i j hij u w k hk
  by_contra hn
  have z := h.path (q (i,u)) (j,w) k hn
  rw [hq] at z
  exact hij (mem_filter.mpr ⟨mem_univ _,reach_mono _ hk.le z⟩)


theorem Equations.obstruct [Infinite K] [DecidableEq R]
    (h : Equations e G L A E Z) (g : Bound G d) (hd : 0 ≤ d)
    (q : R × W → S) (hq : ∀ j, L.site (q j) = e j.1)
    (H : Matrix R R K) (ht : ∀ i j, Z (q i) j = copies W H i j)
    (hr : rows S ≤ rows R * rows (W × Fin p) / 2^100)
    (hs : (d+1)^p + 1 ≤ budget R) :
    matrixPoint (copies (W × Fin p) (Matrix.fromCols (1 : Matrix R R K) H)) ∈
      affineZariskiClosure (matrixPoint '' {M | Cheap M}) := by
  obtain ⟨m,hm⟩ := timed_zero A L.clock (fun s t ht => (h.prev s t ht).1)
  exact border A E q hm Z h.eq H ht _ (h.ball p q hq) hr
    (fun i => (add_le_add_left (nearby_size e g hd p i) 1).trans hs)

end ShiftNet.Width

#print axioms ShiftNet.Width.nearby_size
#print axioms ShiftNet.Width.Equations.path
#print axioms ShiftNet.Width.Equations.ball
#print axioms ShiftNet.Width.Equations.obstruct
