import Cost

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

variable {B : Type} [Field B] {b : ℕ} {c : ℝ} {e : R ↪ V}

variable (φ : B →+* K) (P : Cross B G e b c) (H : Matrix R R K)


theorem one_order (K : Type) [Field K] [IsAlgClosed K] (V : Type)
    [Fintype V] (h : 2 ≤ Fintype.card V) :
    ∃ (n : ℕ) (_ : NeZero n), Fintype.card V ≤ 2*n ∧
      Nonempty (ZMod n ↪ V) ∧ Admissible (ZMod n) K := by
  have a : ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card V ∧ Fintype.card V ≤ 2*n ∧ (n:K) ≠ 0 := by
    by_cases e : (Fintype.card V : K) = 0
    · refine ⟨Fintype.card V-1,by omega,by omega,by omega,?_⟩
      rw [Nat.cast_sub (by omega),e,Nat.cast_one,zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    exact ⟨Fintype.card V,by omega,le_rfl,by omega,e⟩
  obtain ⟨n,hn,h1,h2,hk⟩ := a
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:K) := ⟨hk⟩
  refine ⟨n,inferInstance,h2,Function.Embedding.nonempty_of_card_le ?_,?_⟩
  · simpa only [ZMod.card]
  rw [Admissible,ZMod.card,ZMod.exponent]
  exact ⟨hk,HasEnoughRootsOfUnity.exists_primitiveRoot K n⟩

open Real

theorem half_height {N a : ℝ} (ha : 2 ≤ a) (hv : 1 ≤ N) (hn : N ≤ 2*a) :
    √(log N) / 2 ≤ √(logb 2 a) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := log_nonneg hv
  have hh := log_le_log (by linarith : 0 < N) (show N ≤ a^2 by nlinarith)
  rw [log_pow] at hh
  norm_num at hh
  apply le_sqrt_of_sq_le
  rw [div_pow,sq_sqrt h1,logb]
  exact (le_div_iff₀ hp).mpr (by nlinarith)

end ShiftNet.Width

#print axioms ShiftNet.Width.one_order
#print axioms ShiftNet.Width.half_height
