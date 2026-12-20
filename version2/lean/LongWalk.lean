import LongGraph

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long
variable {V : Type} {G : V → V → Prop} {d : ℕ} {s t : V}

structure Walk (G : V → V → Prop) (s t : V) (d : ℕ) where
  pos : ℕ → V
  start : pos 0 = s
  stop : pos d = t
  step : ∀ i, i < d → G (pos i) (pos (i+1))
  simple : ∀ i j, i ≤ d → j ≤ d → pos i = pos j → i = j

namespace Walk

def segment (w : Walk G s t d) (i : Fin d) := s(w.pos i.val,w.pos (i.val+1))

theorem once (w : Walk G s t d) : Function.Injective w.segment := by
  intro i j h
  rw [segment,segment,Sym2.eq_iff] at h
  rcases h with ⟨h,_⟩|⟨h,b⟩
  · exact Fin.ext (w.simple _ _ i.isLt.le j.isLt.le h)
  have a := w.simple _ _ i.isLt.le j.isLt h
  have c := w.simple _ _ i.isLt j.isLt.le b
  omega

def reverse (w : Walk G s t d) (sym : ∀ {x y}, G x y → G y x) : Walk G t s d where
  pos i := w.pos (d-i)
  start := w.stop
  stop := by simpa using w.start
  step i hi := by
    have e : d-i = d-(i+1)+1 := by omega
    rw [e]
    exact sym (w.step _ (by omega))
  simple i j hi hj eq := by
    have := w.simple _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) eq
    omega

theorem reversed (w : Walk G s t d) (sym : ∀ {x y}, G x y → G y x) (i : Fin d) :
    (w.reverse sym).segment i = w.segment ⟨d-(i.val+1),by omega⟩ := by
  simp only [segment,reverse]
  rw [show d - i.val = d - (i.val+1)+1 by omega, Sym2.eq_swap]

end Walk

namespace Base
variable {n : ℕ} (g : Base n) (k : ℕ)

def root (x : Fin n) : g.Node k := .inl (x,false)

def along (e : g.Edge) : ℕ → g.Node k
  | 0 => g.root k e.val.1
  | i+1 => if h : i ≤ k then .inr (e,⟨i,by omega⟩) else g.root k e.val.2

theorem left_port (e : g.Edge) : g.port k e.property.1 = (e,0) := by
  simp [port,e.property.2,g.rail_of]

theorem right_port (e : g.Edge) : g.port k (g.rev e.property.1) = (e,Fin.last k) := by
  simp only [port,g.rail_rev e.property.1,g.rail_of,ite_eq_right (not_lt.mpr e.property.2.le)]

theorem along_step (e : g.Edge) (i : ℕ) (hi : i < k+2) :
    g.link k (g.along k e i) (g.along k e (i+1)) := by
  cases i with
  | zero =>
    simp only [along,root,link,join]
    exact ⟨e.val.2,e.property.1,(g.left_port k e).symm⟩
  | succ i =>
    by_cases h : i < k
    · simp [along,h.le,show i+1 ≤ k from h,link]
    have h' : i = k := by omega
    subst i
    simp only [along,le_refl,dite_true,dite_eq_right (show ¬k+1 ≤ k by omega),root,
      link,join,Bool.false_eq_true,↓reduceIte]
    exact ⟨e.val.1,g.rev e.property.1,(g.right_port k e).symm⟩

theorem along_simple (e : g.Edge) (i j : ℕ) (hi : i ≤ k+2) (hj : j ≤ k+2)
    (eq : g.along k e i = g.along k e j) : i = j := by
  have h := e.property.2
  cases i <;> cases j <;> simp only [along,root] at eq
  · rfl
  all_goals split_ifs at eq <;> simp at eq <;> omega

def forward (e : g.Edge) : Walk (g.link k) (g.root k e.val.1) (g.root k e.val.2) (k+2) where
  pos := g.along k e
  start := rfl
  stop := by simp [along]
  step := g.along_step k e
  simple := g.along_simple k e

/-- A segment lies on the rail if at least one end is an interior vertex there. -/
def bears (e : g.Edge) (b : Sym2 (g.Node k)) :=
  ∃ i : Fin (k+1), Sum.inr (e,i) ∈ b

theorem forward_bears (e : g.Edge) (j : Fin (k+2)) : g.bears k e ((g.forward k e).segment j) := by
  unfold bears
  by_cases h : j.val ≤ k
  · refine ⟨⟨j.val,by omega⟩,?_⟩
    simp [Walk.segment,forward,along,h]
  have last : j.val = k+1 := by omega
  refine ⟨Fin.last k,?_⟩
  simp [Walk.segment,forward,last,along,Fin.last]

theorem forward_unique (e f : g.Edge) (j : Fin (k+2))
    (h : g.bears k f ((g.forward k e).segment j)) : f = e := by
  have point (i : Fin (k+1)) (a : ℕ) (l : Sum.inr (f,i) = g.along k e a) : f = e := by
    cases a with
    | zero => contradiction
    | succ a =>
      rw [along] at l
      split at l
      · exact (Prod.mk.inj (Sum.inr.inj l)).1
      contradiction
  obtain ⟨i,h⟩ := h
  rw [Walk.segment,Sym2.mem_iff] at h
  exact h.elim (point i j.val) (point i (j.val+1))

def route {x y} (h : g.adj x y) : Walk (g.link k) (g.root k x) (g.root k y) (k+2) :=
  if l : x < y then g.forward k ⟨(x,y),h,l⟩ else
    (g.forward k ⟨(y,x),g.rev h,lt_of_le_of_ne (le_of_not_gt l) (g.ne h).symm⟩).reverse
      (fun {_ _} => g.link_symm k)

theorem track {x y} (h : g.adj x y) (i : Fin (k+2)) :
    ∃ j, (g.route k h).segment i = (g.forward k (g.rail h)).segment j := by
  by_cases l : x < y
  · rw [route,dite_eq_left l,rail,dite_eq_left l]
    exact ⟨i,rfl⟩
  rw [route,dite_eq_right l,rail,dite_eq_right l,Walk.reversed]
  exact ⟨_,rfl⟩

theorem same_edge {x y u v} (h : g.adj x y) (l : g.adj u v) (i j : Fin (k+2))
    (eq : (g.route k h).segment i = (g.route k l).segment j) : s(x,y) = s(u,v) := by
  obtain ⟨a,ha⟩ := g.track k h i
  obtain ⟨b,hb⟩ := g.track k l j
  have key := g.forward_bears k (g.rail h) a
  rw [← ha,eq,hb] at key
  rw [← g.rail_pair h,← g.rail_pair l,g.forward_unique k _ _ b key]

end Base
end ShiftNet.Long
#print axioms ShiftNet.Long.Walk.once
#print axioms ShiftNet.Long.Base.same_edge
