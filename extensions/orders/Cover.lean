import Partners

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


/-- A bounded cluster of terminals over each old vertex, with one internal ring
and one involution implementing every old edge at some port. -/
structure Cover (N : Network V C) (Y L : Type) where
  host : Y → V
  ring : Rings host
  mate : Equiv.Perm Y
  invol : ∀ y, mate (mate y) = y
  port : V → C → Y
  here : ∀ v c, host (port v c) = v
  there : ∀ v c, host (mate (port v c)) = N.link c v
  label : Y → L
  seat : V → L → Y
  atHost : ∀ v i, host (seat v i) = v
  restore : ∀ y, seat (host y) (label y) = y

def Cover.graph (A : Cover N Y L) : Network Y Bool where
  link b := if b then A.mate else A.ring.next

abbrev Tapes (V C L P : Type) := (L × L) × ((C × P) ⊕ V)

variable (A : Cover N Y L) (m : Send V K C P)

def layer (i j : L) (x : Y → Y → K) (v w : V) := x (A.seat v i) (A.seat w j)

def tape : Send Y K Bool (Tapes V C L P)
  | false, y, ((i,j),.inr w) => fun x => layer A i j x (A.host y) w
  | false, y, ((i,j),.inl (c,p)) => fun x =>
      m c ((N.link c).symm (A.host y)) p (layer A i j x)
  | true, y, ((i,j),.inl (c,p)) => fun x => m c (A.host y) p (layer A i j x)
  | _, _, _ => fun _ => 0

theorem simulate (i j : L) {v : V} {s : Signal V K} (h : Knows N m v s) :
    ∀ y, A.host y = v → Knows A.graph (tape A m) y (fun x => s (layer A i j x)) := by
  induction h with
  | start v w =>
    intro y hy
    refine Knows.spread A.ring false ((i,j),.inr w) rfl (A.seat v i) y
      ((A.atHost _ _).trans hy.symm) _ ?_ (Knows.start _ _)
    intro z hz
    simp only [tape,hz,A.atHost]
  | mix a b _ _ ih jh =>
    intro y hy
    exact Knows.mix a b (ih y hy) (jh y hy)
  | pass c v p _ ih =>
    intro y hy
    have h0 : Knows A.graph (tape A m) (A.port v c)
        (tape A m true (A.port v c) ((i,j),.inl (c,p))) := by
      simp only [tape,A.here]
      exact ih _ (A.here _ _)
    have h1 := Knows.pass (N:=A.graph) (m:=tape A m) true (A.port v c) ((i,j),.inl (c,p)) h0
    simp only [tape,A.here] at h1
    refine Knows.spread A.ring false ((i,j),.inl (c,p)) rfl (A.mate (A.port v c)) y
      ((A.there _ _).trans hy.symm) _ ?_ h1
    intro z hz
    simp only [tape,hz,A.there,Equiv.symm_apply_apply]

theorem all_pairs (h : AllPairs N m) : AllPairs A.graph (tape A m) := by
  intro x y
  simpa only [layer,A.restore] using simulate A m (A.label x) (A.label y)
    (h (A.host x) (A.host y)) y rfl

end ShiftNet.Orders

#print axioms ShiftNet.Orders.Cover.graph
#print axioms ShiftNet.Orders.simulate
#print axioms ShiftNet.Orders.all_pairs
