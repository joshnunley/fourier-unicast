import LongGirth
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open Finset
open scoped Classical
namespace ShiftNet.Long

/-- Convert the finite-set certificate to Mathlib's usual cycle-length bound.
The extended girth is infinite in the acyclic case. -/
theorem LongCycles.egirth {X : Type} [Finite X] {G : SimpleGraph X} {L : ℕ}
    (h : LongCycles G.Adj L) : (L : ENat) ≤ G.egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro a w hw
  let S := w.support.tail.toFinset
  have ha : a ∈ S := List.mem_toFinset.mpr (w.end_mem_tail_support hw.not_nil)
  have iff_mem (x : X) : x ∈ S ↔ x ∈ w.support := by
    rw [w.mem_support_iff]
    constructor
    · exact fun u => Or.inr (List.mem_toFinset.mp u)
    rintro (rfl | u)
    · exact ha
    exact List.mem_toFinset.mpr u
  have ht : S.card = w.length := by
    rw [show S = w.support.tail.toFinset from rfl,
        List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support]
    simp
  suffices L ≤ S.card by rw [ht] at this; exact_mod_cast this
  apply h S ⟨a,ha⟩
  intro x hx
  have hn : 1 < (w.toSubgraph.neighborSet x).ncard := by
    rw [hw.ncard_neighborSet_toSubgraph_eq_two ((iff_mem x).mp hx)]
    decide
  obtain ⟨y,hy,z,hz,d⟩ := Set.one_lt_ncard_iff_nontrivial.mp hn
  have local_mem {v} (i : w.toSubgraph.Adj x v) : v ∈ S :=
    (iff_mem v).mpr (w.mem_verts_toSubgraph.mp i.snd_mem)
  change w.toSubgraph.Adj x y at hy
  change w.toSubgraph.Adj x z at hz
  exact ⟨y,local_mem hy,z,local_mem hz,d,hy.adj_sub,hz.adj_sub⟩

end ShiftNet.Long

#print axioms ShiftNet.Long.LongCycles.egirth
