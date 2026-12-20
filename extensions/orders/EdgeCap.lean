import Charges
import Residues

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Mixing
variable {V I K : Type} [CommRing K] {G : Links V} {s d : I → V} {c : ℝ}

open Real Filter

/-- An arbitrary block length and arbitrary local computations are allowed.
Both orientations are charged to one edge. -/
def OnEdges (K : Type) [CommRing K] (G : Links V) (b : ℕ) (B : ℝ) :=
  ∃ (w : ℝ) (P : Program K G (fun z : V × V × Fin b => z.1) (fun z => z.2.1) w),
    ∀ i j, j ∈ G i → (P.uses i j:ℝ) + P.uses j i ≤ B

theorem on_edges_to_total [Fintype V] {b : ℕ} {D B : ℝ} (h : Bound G D) (hb : 0 ≤ B)
    (p : OnEdges K G b B) :
    ExchangeCode K G b ((Fintype.card V:ℝ)*D*B/2) := by
  obtain ⟨w,P,cap⟩ := p
  have x := P.capacity_cost h hb cap
  exact ⟨P.externalOnly.expand (fun _ => Subset.rfl) (by linarith)⟩

def EdgeOrder (d a L : ℝ) (n : ℕ) :=
  ∃ G : Links (Fin n), Bound G d ∧
    ∃ (K : Type) (_ : Field K) (b : ℕ), 0 < b ∧
      OnEdges K G b (L*n*b*(log n)^a)

def MaxLoad (d : ℝ) : Set ℝ :=
  {a | ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, EdgeOrder d a L n}

def MaxLoadSubsequence (d : ℝ) : Set ℝ :=
  {a | ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop, EdgeOrder d a L n}

theorem edge_to_sequence {d a : ℝ} (hd : 1 ≤ d) (h : a ∈ MaxLoadSubsequence d) :
    a ∈ AlongSequence d := by
  obtain ⟨L,hL,ha⟩ := h
  refine ⟨d*L/2,by positivity,?_⟩
  apply (ha.and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨⟨G,g,F,f,b,hb,C⟩,hn⟩
  refine ⟨G,g,F,f,b,hb,?_⟩
  have lp : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have z := on_edges_to_total g (by positivity) C
  rw [Fintype.card_fin] at z
  convert z using 1
  ring

end ShiftNet.Mixing

namespace ShiftNet.Orders
open ShiftNet.Mixing
variable {V C P : Type} [Fintype V] [Fintype C] [Fintype P] {N : Network V C}
variable {m : Send V ℤ C P}

theorem implement_edges (K : Type) [CommRing K] (S : Schedule N m) {B : ℝ}
    (hp : ∀ i j, (N.load P i j:ℝ) ≤ B) :
    OnEdges K (links N) 1 B := by
  refine ⟨_,one K S,?_⟩
  intro i j _
  have count (x y : V) : (one K S).uses x y =
      (univ.filter (fun c => N.link c x = y)).card * Fintype.card P := by
    change (univ.filter (fun e : Event V C P => e.2.1 = x ∧ N.link e.1 e.2.1 = y)).card = _
    exact directed N x y
  rw [count,count,← Nat.cast_add,← add_mul]
  exact hp i j

end ShiftNet.Orders

#print axioms ShiftNet.Mixing.on_edges_to_total
#print axioms ShiftNet.Mixing.edge_to_sequence
#print axioms ShiftNet.Orders.implement_edges
