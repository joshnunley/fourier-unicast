import LongGraph

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long

/-- Every nonempty subgraph of minimum degree at least two has at least
L vertices. Applied to the vertices of a simple cycle, this bounds girth. -/
def LongCycles {X : Type} (G : X → X → Prop) (L : ℕ) :=
  ∀ S : Finset X, S.Nonempty →
    (∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G x y ∧ G x z) → L ≤ S.card

namespace Base
variable {n : ℕ} (g : Base n) (k : ℕ)

theorem girth (hk : 0 < k) : LongCycles (g.link k) (k+2) := by
  intro S ne step
  have noleaf (x : Fin n) : (Sum.inl (x,true) : g.Node k) ∉ S := by
    intro mem
    obtain ⟨y,_,z,_,hne,hy,hz⟩ := step _ mem
    rw [← g.mem_near k,g.leaf,mem_singleton] at hy hz
    exact hne (hy.trans hz.symm)
  have some_lane : ∃ e i, Sum.inr (e,i) ∈ S := by
    obtain ⟨u,hu⟩ := ne
    rcases u with ⟨x,b⟩|⟨e,i⟩
    · obtain ⟨y,hy,_,_,_,h,_⟩ := step _ hu
      rcases y with ⟨y,c⟩|⟨e,i⟩
      · contradiction
      exact ⟨e,i,hy⟩
    exact ⟨e,i,hu⟩
  obtain ⟨e,i,hi⟩ := some_lane
  have both (j : Fin (k+1)) (hj : Sum.inr (e,j) ∈ S) :
      g.prev k e j ∈ S ∧ g.next k e j ∈ S := by
    obtain ⟨y,hy,z,hz,d,a,b⟩ := step _ hj
    have key (x : g.Node k) (mx : x ∈ S) (ax : g.link k (.inr (e,j)) x) :
        x = g.prev k e j ∨ x = g.next k e j := by
      rcases g.internal k hk e j ax with h|h|rfl
      · exact .inl h
      · exact .inr h
      exact absurd mx (noleaf _)
    rcases key y hy a with rfl|rfl <;> rcases key z hz b with rfl|rfl <;>
      first | exact ⟨hy,hz⟩ | exact ⟨hz,hy⟩ | exact absurd rfl d
  have down (j : ℕ) (hj : j ≤ i.val) :
      Sum.inr (e,⟨i.val-j,by omega⟩) ∈ S := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      have a := (both _ (ih (by omega))).1
      simp only [prev,dite_eq_left (show 0 < i.val-j by omega)] at a
      simpa only [Nat.sub_sub] using a
  have start : Sum.inr (e,(0 : Fin (k+1))) ∈ S := by
    simpa using down i.val le_rfl
  have all (j : ℕ) (hj : j ≤ k) : Sum.inr (e,⟨j,by omega⟩) ∈ S := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have a := (both _ (ih (by omega))).2
      simpa only [next,dite_eq_left (show j < k by omega)] using a
  have root : Sum.inl (e.val.1,false) ∈ S := by
    simpa [prev] using (both 0 start).1
  let f (j : Fin (k+1)) : g.Node k := .inr (e,j)
  have emb : Function.Injective f := by intro x y h; simpa [f] using h
  let v : g.Node k := .inl (e.val.1,false)
  have sub : insert v (univ.image f) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact root
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact all j.val (by omega)
  have count := card_le_card sub
  rw [card_insert_of_notMem (by simp [v,f]),card_image_of_injective _ emb,card_univ,
    Fintype.card_fin] at count
  exact count

end Base
end ShiftNet.Long
#print axioms ShiftNet.Long.Base.girth
