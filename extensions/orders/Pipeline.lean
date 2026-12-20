import Calendar
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders
variable {V C P : Type} [Fintype V] {N : Network V C}
variable {m : Send V ℤ C P} {q r : ℕ}

open Filter
open scoped Topology

def orderOfSend (S : Schedule N m) (e : Event V C P) : ℕ := (S.time e).getD 0

abbrev Timing (S : Schedule N m) (r q : ℕ) :=
  Calendar (edge N) (orderOfSend S) r q

variable {S : Schedule N m}

/-- Every receive used in a transmission is available strictly before its new tick. -/
theorem timely (T : Timing S r q) (b : ℕ) (i : Fin r) (e : Event V C P)
    (t : ℕ) (h : S.time e = some t) :
    (S.emit e t h).allowed N (fun f => active S f ∧ T.tick b i f < T.tick b i e) e.2.1 := by
  apply Recipe.mono _ _ (S.ready e t h)
  rintro f ⟨u,hu,lt⟩
  exact ⟨⟨u,hu⟩,T.earlier b i _ _ (by simpa only [orderOfSend,hu,h,Option.getD_some] using lt)⟩

/-- Inside a block the preceding exchange can be decoded before the next begins. -/
theorem phase_ready (T : Timing S r q) (b : ℕ) {i j : Fin r} (h : i < j)
    (e : Event V C P) (v w : V) :
    (S.decode v w).allowed N (fun f => active S f ∧ T.tick b i f < T.tick b j e) w := by
  apply Recipe.mono _ _ (S.done v w)
  exact fun f h' => ⟨h',T.phase _ _ _ _ _ h⟩

theorem finish_ready (T : Timing S r q) {b B : ℕ} (h : b < B) (i : Fin r) (v w : V) :
    (S.decode v w).allowed N
      (fun f => active S f ∧ T.tick b i f < T.startup + q*r*B) w := by
  apply Recipe.mono _ _ (S.done v w)
  exact fun f h' => ⟨h',T.finish B _ h _ _⟩

/-- Arithmetic rate for a calendar. The code supplies the payload separately. -/
def TimingLimit (S : Schedule N m) (r q : ℕ) :=
  ∃ T : Timing S r q, ∀ k : ℕ, Tendsto
    (fun B : ℕ => (k:ℝ)*B / (T.startup + ((q:ℝ)*r)*B)) atTop (𝓝 ((k:ℝ)/(q*r:ℝ)))

theorem deliver [Fintype C] [Fintype P] (S : Schedule N m) (cap : ∀ v w, N.load P v w ≤ q)
    (hq : 0 < q) (hr : 0 < r) : TimingLimit S r q := by
  obtain ⟨off,sep⟩ := residues cap
  obtain ⟨T⟩ := pipeline (orderOfSend S) hq hr off (resource:=edge N) sep
  refine ⟨T,fun k => ?_⟩
  simpa only [zero_add] using tendsto_add_mul_div_add_mul_atTop_nhds
    (0:ℝ) T.startup k (d:=(q:ℝ)*r) (by positivity)

end ShiftNet.Orders

#print axioms ShiftNet.Orders.timely
#print axioms ShiftNet.Orders.phase_ready
#print axioms ShiftNet.Orders.finish_ready
#print axioms ShiftNet.Orders.deliver
