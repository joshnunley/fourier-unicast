import Circuit
import PrimeGroup0

/-! From the straight-line program used by the upstream Fourier theorem to our gate placement interface, with exactly the same gate count. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
open OAI.LinearAlgebra.FiniteFourier
variable {I A B K O : Type} [CommRing K] {s : ℕ}

theorem Built.move {arg : Bool → A → I ⊕ A} {val : I ⊕ A → Row I K}
    {arg' : Bool → B → I ⊕ B} {val' : I ⊕ B → Row I K}
    (f : A → B) (step : ∀ i b, arg' b (f i) = Sum.map id f (arg b i))
    (keep : ∀ w, val' (Sum.map id f w) = val w)
    {w : I ⊕ A} (h : Built arg val w) : Built arg' val' (Sum.map id f w) := by
  induction h with
  | source i => exact .source i
  | gate a p q _ _ e left right =>
    refine Built.gate (f a) p q (by rw [step]; exact left) (by rw [step]; exact right) ?_
    intro x
    rw [step,step,keep,keep,← e]
    exact congrFun (keep (.inr a)) x

def values (p : Program K I s) (w : I ⊕ Fin s) : Row I K := fun x => Sum.elim x (p.value x) w

lemma implement (p : Program K I s) :
    ∃ arg : Bool → Fin s → I ⊕ Fin s, ∀ w, Built arg (values p) w := by
  induction p with
  | nil =>
    refine ⟨fun _ i => Fin.elim0 i,?_⟩
    rintro (i|j)
    · exact .source i
    · exact Fin.elim0 j
  | @step r p g ih =>
    obtain ⟨a,h⟩ := ih
    let lift : I ⊕ Fin r → I ⊕ Fin (r+1) := Sum.map id Fin.succ
    let arg : Bool → Fin (r+1) → I ⊕ Fin (r+1) := fun b =>
      Fin.cases (lift (if b then g.right else g.left)) (fun i => lift (a b i))
    have keep (w : I ⊕ Fin r) : values (p.step g) (lift w) = values p w := by cases w <;> rfl
    have old (w : I ⊕ Fin r) : Built arg (values (p.step g)) (lift w) :=
      Built.move Fin.succ (fun _ _ => rfl) keep (h w)
    refine ⟨arg,?_⟩
    rintro (i|j)
    · exact .source i
    · refine Fin.cases ?_ (fun i => old (.inr i)) j
      refine Built.gate 0 g.leftCoeff g.rightCoeff (old g.left) (old g.right) ?_
      intro x
      change _ = g.leftCoeff * values (p.step g) (lift g.left) x +
        g.rightCoeff * values (p.step g) (lift g.right) x
      rw [keep,keep]
      rfl

theorem import_program [Nonempty I] (p : OAI.LinearAlgebra.FiniteFourier.Circuit K I O s) :
    ∃ C : ShiftNet.Circuit I (Fin s) O K, C.run = p.eval := by
  obtain ⟨arg,h⟩ := implement p.program
  let w (o : O) : I ⊕ Fin s := match p.output o with
    | .zero => .inl (Classical.arbitrary I)
    | .scaled _ j => j
  let v (o : O) : K := match p.output o with
    | .zero => 0
    | .scaled a _ => a
  refine ⟨⟨arg,values p.program,by intros; rfl,h,w,v⟩,?_⟩
  funext x o
  change v o * values p.program (w o) x = (p.output o).eval _
  cases he : p.output o <;> simp [w,v,he,Readout.eval,values]

end ShiftNet

#print axioms ShiftNet.Built.move
#print axioms ShiftNet.values
#print axioms ShiftNet.implement
#print axioms ShiftNet.import_program
