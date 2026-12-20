import ScaleCost

noncomputable section
open Finset
open scoped Classical NNReal Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace ShiftNet.Width

variable {K : Type} [Field K]
variable {R C D W : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype W]
open Real

open ShiftNet.Mixing

/-- Uniform degree and size dependence. The only additional input concerns
spectral placements over the algebraic closure of the group's coefficient field. -/
theorem exchange_floor (plane : PlaneInput (AlgebraicClosure K)) {d : ℝ} (hd : 1 ≤ d) :
    ExchangeFloor K d (startSize d) (rate d) := by
  intro V _ _ G g n b hb w code
  obtain ⟨hN,hy⟩ := large_size n
  have h4 : 4 ≤ Fintype.card V := by exact_mod_cast hN
  obtain ⟨a,ne,ha,⟨e⟩,had⟩ := one_order (AlgebraicClosure K) V (by omega)
  have ha' : rows V ≤ 2*rows (ZMod a) := by
    rw [rows,rows,ZMod.card]
    exact_mod_cast ha
  have h2 : 2 ≤ rows (ZMod a) := by
    rw [rows,ZMod.card]
    exact_mod_cast (show 2 ≤ a by omega)
  have h1 : 1 ≤ rows V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  obtain ⟨hm,p,hp,ht,hs⟩ := depth hd hy (half_height h2 h1 ha')
  have hp' : 0 < p := by exact_mod_cast (show (0:ℝ) < p by linarith)
  obtain ⟨P⟩ := restrict_exchange e code
  have hh := cross_cost (algebraMap K (AlgebraicClosure K)) P plane had hm g
    (by linarith) hb hp' hs
  exact scale_cost (by positivity) ha' (by positivity)
    (by linarith [(log_degree hd).1]) hp ht hh

def AllPlanes : Prop := ∀ (B : Type) [Field B], PlaneInput (AlgebraicClosure B)

/-- At most N^(δN) permutations, even when each chooses its own block length. -/
theorem permutation_floor (plane : AllPlanes) {δ : ℝ} (hδ : 0 < δ) (deg : ℝ) :
    ∃ cutoff scale : ℝ, 0 < scale ∧
      ∀ (B : Type) [Field B] (V : Type) [Fintype V] [Nonempty V] (G : Links V),
        Bound G deg → cutoff ≤ (Fintype.card V:ℝ) →
        ((feasible B G (scale*√(log (Fintype.card V)))).card:ℝ) <
          (Fintype.card V:ℝ)^(δ*Fintype.card V) := by
  obtain ⟨r,hr⟩ := permutation_count hδ deg
  let d := max 1 (deg+r)
  obtain ⟨n,c,hc,h⟩ := hr (startSize d) (rate d) (rate_pos (le_max_left _ _))
  refine ⟨n,c,hc,?_⟩
  intro B _ V _ _ G g z
  apply h _ G g z
  intro T _ _ H hb
  exact exchange_floor (K:=B) (plane B) (le_max_left _ _ : 1 ≤ d) H
    ⟨hb.symm,hb.simple,fun i => (hb.degree i).trans (le_max_right _ _)⟩

end ShiftNet.Width

#print axioms ShiftNet.Width.exchange_floor
#print axioms ShiftNet.Width.permutation_floor
