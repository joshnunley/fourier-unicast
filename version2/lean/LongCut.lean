import LongGraph

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long.Base
variable {n : ℕ} (g : Base n) (k : ℕ)

/-- Put all interior vertices but the last into the smaller endpoint's cluster.
The last vertex, and hence the tap at the other end, belongs to the larger. -/
def gate {x y} (h : g.adj x y) : g.Node k :=
  .inr (g.rail h, if x < y then ⟨k-1,by omega⟩ else Fin.last k)

theorem to_last (e : g.Edge) {i j : Fin (k+1)}
    (step : i.val+1 = j.val ∨ j.val+1 = i.val) (ne : i ≠ Fin.last k)
    (eq : j = Fin.last k) :
    ∃ h : g.adj (g.side k (e,i)) (g.side k (e,j)),
    Sum.inr (e,i) = g.gate k h ∧ Sum.inr (e,j) = g.gate k (g.rev h) := by
  subst j
  simp only [Fin.val_last] at step
  have hi : i = ⟨k-1,by omega⟩ := Fin.ext (by simp; omega)
  have r : g.side k (e,i) = e.val.1 := by simp [side,ne]
  have t : g.side k (e,Fin.last k) = e.val.2 := by simp [side]
  rw [r,t]
  refine ⟨e.property.1,?_,?_⟩
  · simp [gate,g.rail_of,e.property.2,hi]
  · simp only [gate,g.rail_rev e.property.1,g.rail_of,ite_eq_right (not_lt.mpr e.property.2.le)]

theorem cross (hk : 0 < k) {u v} (a : g.link k u v)
    (hne : g.owner k u ≠ g.owner k v) :
    ∃ h : g.adj (g.owner k u) (g.owner k v),
      u = g.gate k h ∧ v = g.gate k (g.rev h) := by
  rcases u with ⟨x,b⟩|⟨e,i⟩ <;> rcases v with ⟨y,c⟩|⟨f,j⟩
  · contradiction
  · exact absurd (g.join_side k hk (x:=x) (b:=b) (a:=(f,j)) a).symm hne
  · exact absurd (g.join_side k hk (x:=y) (b:=c) (a:=(e,i)) a) hne
  · change e = f ∧ _ at a
    obtain ⟨rfl,step⟩ := a
    change g.side k (e,i) ≠ g.side k (e,j) at hne
    by_cases ri : i = Fin.last k
    · have rj : j ≠ Fin.last k := by intro hj; exact hne (by rw [ri,hj])
      obtain ⟨h,p,q⟩ := g.to_last k e (Or.symm step) rj ri
      exact ⟨g.rev h,q,p⟩
    have rj : j = Fin.last k := by
      by_contra nj
      exact hne (by simp [side,ri,nj])
    exact g.to_last k e step ri rj

end ShiftNet.Long.Base

#print axioms ShiftNet.Long.Base.cross
