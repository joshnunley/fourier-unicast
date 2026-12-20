import LongWalk
import LongFlow

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long.Base

variable {n : ℕ} (g : Base n) (k : ℕ)

def takeoff (x : Fin n) : Walk (g.link k) (g.tip k x) (g.root k x) 2 where
  pos i := if i = 0 then g.tip k x else if i = 1 then .inr (g.tap k x) else g.root k x
  start := rfl
  stop := rfl
  step i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · change g.join k x true (g.tap k x)
      simp [join]
    · change g.join k x false (g.tap k x)
      simp only [join,Bool.false_eq_true,↓reduceIte]
      exact ⟨g.pick x,g.chosen x,rfl⟩
  simple i j hi hj eq := by
    simp only [tip,root] at eq
    split_ifs at eq <;> simp at eq <;> omega

def landing (x : Fin n) := (g.takeoff k x).reverse (fun {_ _} => g.link_symm k)

theorem home (hk : 0 < k) (x : Fin n) (i : ℕ) :
    g.owner k ((g.takeoff k x).pos i) = x := by
  simp only [takeoff]
  split_ifs
  · rfl
  · exact g.side_port k hk _
  rfl

theorem equal_home (hk : 0 < k) {x y : Fin n} {i j : Fin 2}
    (h : (g.takeoff k x).segment i = (g.takeoff k y).segment j) : x = y := by
  rw [Walk.segment,Walk.segment,Sym2.eq_iff] at h
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> simpa only [g.home k hk] using congrArg (g.owner k) h

def leg (x : Fin n) (b : Bool) :
    Walk (g.link k) (if b then g.root k x else g.tip k x)
      (if b then g.tip k x else g.root k x) 2 := by
  cases b
  · exact g.takeoff k x
  exact g.landing k x

theorem leg_segment (x : Fin n) (b : Bool) (i : Fin 2) :
    ∃ j, (g.leg k x b).segment i = (g.takeoff k x).segment j := by
  cases b
  · exact ⟨i,rfl⟩
  exact ⟨_,Walk.reversed (g.takeoff k x) (fun {_ _} => g.link_symm k) i⟩

theorem leg_equal (hk : 0 < k) {x y : Fin n} {b c : Bool} {i j : Fin 2}
    (h : (g.leg k x b).segment i = (g.leg k y c).segment j) : x = y := by
  obtain ⟨a,r⟩ := g.leg_segment k x b i
  obtain ⟨d,t⟩ := g.leg_segment k y c j
  rw [r,t] at h
  exact g.equal_home k hk h

/-- Self transmissions in the old tape do not occupy a single physical hop. -/
def length (k : ℕ) (x y : Fin n) : ℕ := if x = y then 0 else k+2

def shuttle {x y} (h : x = y ∨ g.adj x y) :
    Walk (g.link k) (g.root k x) (g.root k y) (length k x y) := by
  by_cases eq : x = y
  · subst y
    rw [length,ite_eq_left rfl]
    exact ⟨fun _ => g.root k x,rfl,rfl,fun _ a => False.elim (Nat.not_lt_zero _ a),
      fun _ _ _ _ _ => by omega⟩
  rw [length,ite_eq_right eq]
  exact g.route k (h.resolve_left eq)

private theorem cast_pos {X : Type} {G : X → X → Prop} {x y : X} {a b : ℕ}
    (eq : a = b) (w : Walk G x y a) (i : ℕ) :
    (cast (congrArg (Walk G x y) eq) w).pos i = w.pos i := by subst b; rfl

theorem shuttle_segment {x y} (h : x = y ∨ g.adj x y) (i : Fin (length k x y)) :
    ∃ r : g.adj x y, ∃ j, (g.shuttle k h).segment i = (g.route k r).segment j := by
  have ne : x ≠ y := by intro e; have := i.isLt; simp [length,e] at this
  refine ⟨h.resolve_left ne,⟨i.val,by simpa [length,ne] using i.isLt⟩,?_⟩
  have eq : k+2 = length k x y := by simp [length,ne]
  have hw : g.shuttle k h =
      cast (congrArg (Walk (g.link k) (g.root k x) (g.root k y)) eq)
        (g.route k (h.resolve_left ne)) := by
    simp only [shuttle,dite_eq_right ne]
    rfl
  rw [hw]
  simp only [Walk.segment]
  rw [cast_pos eq (g.route k (h.resolve_left ne)),cast_pos eq (g.route k (h.resolve_left ne))]

theorem shuttle_equal {x y u v} {h : x = y ∨ g.adj x y} {l : u = v ∨ g.adj u v}
    {i : Fin (length k x y)} {j : Fin (length k u v)}
    (eq : (g.shuttle k h).segment i = (g.shuttle k l).segment j) : s(x,y) = s(u,v) := by
  obtain ⟨a,i',r⟩ := g.shuttle_segment k h i
  obtain ⟨b,j',t⟩ := g.shuttle_segment k l j
  rw [r,t] at eq
  exact g.same_edge k a b i' j' eq

end ShiftNet.Long.Base

#print axioms ShiftNet.Long.Base.leg_equal
#print axioms ShiftNet.Long.Base.shuttle_equal
