import Assembly


noncomputable section
open scoped Classical
open Finset
namespace ShiftNet.Mixing

variable {V : Type} [Fintype V]


/-- Neighbor lists of additional undirected links. -/
abbrev Links (V : Type) := V → Finset V

structure Bound (G : Links V) (r : ℝ) : Prop where
  symm : ∀ i j, j ∈ G i → i ∈ G j
  simple : ∀ i, i ∉ G i
  degree : ∀ i, ((G i).card : ℝ) ≤ r

def extra (P : V → V → Prop) (i : V) : Finset V :=
  ((univ.filter (P i)) ∪ (univ.filter (fun j => P j i))).erase i

def onLinks (G : Links V) (P : V → V → Prop) :=
  ∀ i j, P i j → i = j ∨ j ∈ G i

theorem extra_on (P : V → V → Prop) : onLinks (extra P) P := by
  intro i j h
  by_cases e : i = j
  · exact Or.inl e
  exact Or.inr (mem_erase.mpr ⟨Ne.symm e,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)

theorem extra_bound (P : V → V → Prop) {a r : ℝ}
    (p : ∀ i, ((univ.filter (P i)).card:ℝ) ≤ a)
    (q : ∀ j, ((univ.filter (fun i => P i j)).card:ℝ) ≤ a)
    (ar : 2*a ≤ r) : Bound (extra P) r := by
  refine ⟨?_,fun i => notMem_erase i _,?_⟩
  · intro i j h
    simp only [extra,mem_erase,mem_union,mem_filter,mem_univ,true_and] at h ⊢
    exact ⟨Ne.symm h.1,h.2.symm⟩
  intro i
  let s := univ.filter (P i)
  let u := univ.filter (fun j => P j i)
  have z : (extra P i).card ≤ s.card + u.card :=
    (card_le_card (erase_subset i _)).trans (card_union_le s u)
  have z' : ((extra P i).card:ℝ) ≤ (s.card:ℝ) + u.card := by exact_mod_cast z
  exact z'.trans ((add_le_add (p i) (q i)).trans (by linarith))

variable {G H : Links V} {r s : ℝ}

omit [Fintype V] in
theorem Bound.union (u : Bound G r) (v : Bound H s) :
    Bound (fun i => G i ∪ H i) (r+s) := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    exact mem_union.mpr ((mem_union.mp h).imp (u.symm i j) (v.symm i j))
  · intro i
    simp [u.simple i,v.simple i]
  intro i
  exact le_trans (by exact_mod_cast card_union_le (G i) (H i) :
    ((G i ∪ H i).card:ℝ) ≤ ((G i).card:ℝ) + (H i).card)
    (add_le_add (u.degree i) (v.degree i))

theorem permutation_bound (π : Equiv.Perm V) {r : ℝ} (hr : 2 ≤ r) :
    Bound (extra (fun i j => π i = j)) r := by
  apply extra_bound _ (a:=1)
  · intro i
    have h : (univ.filter fun j => π i = j) = {π i} := by ext; simp [eq_comm]
    rw [h]; simp
  · intro j
    have h : (univ.filter fun i => π i = j) = {π.symm j} := by
      ext; simp [Equiv.eq_symm_apply]
    rw [h]; simp
  linarith

theorem sparse_bound {t r : ℝ} {X : V → V → ℝ} (u : Sparse X t) (ht : 0 < t)
    (hr : 6/t ≤ r) : Bound (extra (fun i j => 0 < X i j)) r := by
  apply extra_bound _ (a:=3/t)
  · exact fun i => (le_div_iff₀ ht).mpr (u.rows i)
  · exact fun j => (le_div_iff₀ ht).mpr (u.cols j)
  exact (show 2 * (3/t) = 6/t by ring).trans_le hr

end ShiftNet.Mixing

#print axioms ShiftNet.Mixing.extra_on
#print axioms ShiftNet.Mixing.extra_bound
#print axioms ShiftNet.Mixing.Bound.union
#print axioms ShiftNet.Mixing.permutation_bound
#print axioms ShiftNet.Mixing.sparse_bound
