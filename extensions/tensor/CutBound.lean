import Cut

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


theorem cut_exchange [Fintype V] (hn : 2 ≤ Fintype.card V)
    (b : ℕ) (h : ExchangeCode K G b c) :
    (Fintype.card V:ℝ)^2 * b / 9 ≤ c := by
  let k := Fintype.card V / 2
  have p : Nonempty ((Fin k × Bool) ↪ V) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨e⟩ := p
  let f : Fin k × Fin k × Fin b → V × V × Fin b :=
    fun z => (e (z.1,false),e (z.2.1,true),z.2.2)
  obtain ⟨P⟩ := h
  have hi : Function.Injective f := by
    rintro ⟨i,j,x⟩ ⟨v,w,y⟩
    simp [f,e.injective.eq_iff]
  have bound := cut (P.restrict f hi) (by intro i j; simp [f,e.injective.eq_iff])
  simp only [rows,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at bound
  have h3 : (Fintype.card V:ℝ) ≤ 3*k := by
    exact_mod_cast (show Fintype.card V ≤ 3*k by omega)
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (Nat.cast_nonneg b)]

end ShiftNet.Width

#print axioms ShiftNet.Width.cut_exchange
