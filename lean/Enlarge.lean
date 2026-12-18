import Groups

/-! Growing to any requested size up to twice the initial size. Two slots at the source and two at the destination give four copies. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V W C P K : Type} [CommRing K] [Fintype V] [Fintype W]
namespace Groups
variable (g : Groups V W) (N : Network V C) (m : Send V K C P) (s : K)

abbrev Extra (W P : Type) := (Bool × Bool) × (P ⊕ Bool × W)

def enlarged : Network W (Option C) where
  link
    | none => (rings g.owner).next
    | some c => (N.link c).extendDomain g.core.toEquivRange

lemma old_link (c : C) (v : V) :
    (g.enlarged N).link (some c) (g.core v) = g.core (N.link c v) :=
  (N.link c).extendDomain_apply_image g.core.toEquivRange v

def project (i j : Bool) (x : W → W → K) (v w : V) :=
  x (g.slot v i) (g.slot w j)

def tape : Send W K (Option C) (Extra W P)
  | none, u, ((i,_),.inr (false,w)) => fun x => x (g.slot (g.owner u) i) w
  | none, u, ((_,j),.inr (true,w)) => fun x => s * x w (g.slot (g.owner u) j)
  | some c, u, ((i,j),.inl p) => fun x => m c (g.owner u) p (g.project i j x)
  | _, _, _ => fun _ => 0

lemma to_core (v w : V) (i j : Bool) :
    Knows (g.enlarged N) (g.tape m s) (g.core v) (fun x => g.project i j x v w) := by
  refine Knows.spread (rings g.owner) none ((i,j),.inr (false,g.slot w j)) rfl
    (g.slot v i) (g.core v) ((g.correct _ _).trans (g.home _).symm) _ ?_ (Knows.start _ _)
  intro u hu
  simp only [tape,project,hu,g.correct]

lemma simulate (i j : Bool) {v : V} {y : Signal V K} (h : Knows N m v y) :
    Knows (g.enlarged N) (g.tape m s) (g.core v) (fun x => y (g.project i j x)) := by
  induction h with
  | start v w => exact g.to_core N m s v w i j
  | mix a b _ _ ih jh => exact Knows.mix a b ih jh
  | pass c v p _ ih =>
    have e : g.tape m s (some c) (g.core v) ((i,j),.inl p) =
        fun x => m c v p (g.project i j x) := by simp only [tape,g.home]
    have h' := Knows.pass (N := g.enlarged N) (m := g.tape m s)
      (some c) (g.core v) ((i,j),.inl p) (by rw [e]; exact ih)
    rw [g.old_link,e] at h'
    exact h'

theorem enlarge (ok : Scaled N m s) : Scaled (g.enlarged N) (g.tape m s) s := by
  intro a b
  obtain ⟨v,i,rfl⟩ := g.covers a
  obtain ⟨w,j,rfl⟩ := g.covers b
  refine Knows.spread (rings g.owner) none ((i,j),.inr (true,g.slot v i)) rfl
    (g.core w) (g.slot w j) ((g.home _).trans (g.correct _ _).symm) _ ?_
    (g.simulate N m s i j (ok v w))
  intro u hu
  simp only [tape,hu,g.home]

end Groups
end ShiftNet

#print axioms ShiftNet.Groups.enlarged
#print axioms ShiftNet.Groups.old_link
#print axioms ShiftNet.Groups.project
#print axioms ShiftNet.Groups.tape
#print axioms ShiftNet.Groups.to_core
#print axioms ShiftNet.Groups.simulate
#print axioms ShiftNet.Groups.enlarge
