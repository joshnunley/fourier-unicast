import LongServe
import LongCycles
import LongRescale
import LongRate
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace ShiftNet.Long

variable {n : ℕ} (N : Network (Fin n) Bool)

def cubic (h : ∀ x, (N.neighbors x).card = 3) : Base n where
  adj := N.adjacent
  rev := by
    rintro x y ⟨d,b,u|u⟩
    · exact ⟨d.symm,b,.inr u⟩
    exact ⟨d.symm,b,.inl u⟩
  ne := fun a => a.1
  degree x := by
    have same : univ.filter (N.adjacent x) = N.neighbors x := by ext; simp [N.mem_neighbors]
    rw [same,h]

theorem return_flow (h : ∀ x, (N.neighbors x).card = 3) {I : Type} [Fintype I]
    {s t : I → Fin n} {c : ℝ} (q : Flow (cubic N h).adj s t c) :
    Nonempty (N.Sessions s t c) :=
  ⟨⟨q.nonnegative,q.flow,q.positive,q.support,q.budget,q.balance⟩⟩

/-- The calls are scheduled on physical links. After the fixed startup,
each period carries a new block of n symbols for each pair. -/
def Streams {X : Type} (G : X → X → Prop) (s t : Fin (n/2) → X) (q : ℕ) :=
  ∃ (E : Type) (_ : Fintype E) (c : E → Call G) (p : E → Payload (Fin (n/2) × Fin n))
    (rank : E → ℕ) (T : Timed c rank q),
      Valid (fun i => s i.1) (fun i => t i.1) c p rank ∧
      Tendsto (fun B : ℕ => (n:ℝ)*B / (T.startup + (q:ℝ)*B)) atTop (𝓝 ((n:ℝ)/q))

/-- A finite witness. A unit flow of shared undirected capacity c would give
rate 1/c on unit links. The code has per-pair rate n/q. -/
def LeafInstance (n k q : ℕ) (b C : ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (H : SimpleGraph X) (col : X → Bool)
      (z : Fin (n/2) × Bool ↪ X),
    let G := H.Adj
    Fintype.card X = order n k ∧ (↑(k+2 : ℕ) : ENat) ≤ H.egirth ∧
    (∀ x, (univ.filter (G x)).card ≤ 3) ∧ (∀ x y, G x y → col x ≠ col y) ∧
    (∀ i, (univ.filter (G (z i))).card = 1) ∧ LongCycles G (k+2) ∧
    Streams (n:=n) G (fun i => z (i,false)) (fun i => z (i,true)) q ∧
    (∀ c : ℝ, Flow G (fun i => z (i,false)) (fun i => z (i,true)) c →
      log n ≤ 2952*c ∧ q * (log (Fintype.card X))^b ≤ C*n*c) ∧
    ∀ R : ℝ, 0 < R → Routing G (fun i => z (i,false)) (fun i => z (i,true)) R →
      (log (Fintype.card X))^b * R ≤ C * ((n:ℝ)/q)

theorem lift_graph (h : ∀ x, (N.neighbors x).card = 3) {k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (ev : 2 ∣ k)
    (s : Fin (n/2) × Bool ↪ Fin n) (perm : Equiv.Perm (Fin n))
    (pair : ∀ i, perm (s (i,false)) = s (i,true))
    (cost : ∀ c, N.Sessions (fun i => s (i,false)) (fun i => s (i,true)) c →
      log n ≤ 2952*c) {P : Type} [Fintype P] {m : Send (Fin n) ℤ Bool P} (S : Schedule N m)
    {a b L C : ℝ} (cap : ∀ x y, (N.load P x y:ℝ) ≤ L*n*(log n)^a)
    (bound : ∀ c : ℝ, log n ≤ 2952*c →
      (period L a n : ℝ) * (log (order n k))^b ≤ C * n * c) :
    LeafInstance n k (period L a n) b C := by
  let g := cubic N h
  let z : Fin (n/2) × Bool ↪ g.Node k :=
    ⟨g.tip k ∘ s,fun _ _ e => s.injective (Prod.mk.inj (Sum.inl.inj e)).1⟩
  let H : SimpleGraph (g.Node k) :=
    ⟨g.link k,⟨fun _ _ => g.link_symm k⟩,⟨fun _ h => g.link_ne k h rfl⟩⟩
  refine ⟨g.Node k,inferInstance,H,g.color k,z,g.cardinal k,
    LongCycles.egirth (G:=H) (g.girth k hk),g.max_degree k hk,
    fun _ _ => g.bipartite k ev,?_,g.girth k hk,?_,?_⟩
  · intro i
    change (g.near k (.inl (s i,true))).card = 1
    rw [g.leaf,card_singleton]
  · have load (x y) : N.load P x y ≤ ⌈L*n*(log n)^a⌉₊ :=
      Nat.cast_le.mp ((cap x y).trans (Nat.le_ceil _))
    obtain ⟨E,ef,d,p,r,legal,⟨T⟩⟩ := g.serve k s S perm hn hk pair load (fun _ _ => Iff.rfl)
    refine ⟨E,ef,d,p,r,T,legal,?_⟩
    have hq : 0 < (period L a n : ℝ) := by unfold period; positivity
    simpa only [zero_add] using tendsto_add_mul_div_add_mul_atTop_nhds
      (0:ℝ) T.startup n (d:=(period L a n:ℝ)) hq.ne'
  have routed (c : ℝ) (f : Flow (g.link k) (fun i => z (i,false)) (fun i => z (i,true)) c) :
      log n ≤ 2952*c ∧ (period L a n : ℝ) * (log (Fintype.card (g.Node k)))^b ≤ C*n*c := by
    have q : Flow (g.link k) (g.tip k ∘ fun i => s (i,false)) (g.tip k ∘ fun i => s (i,true)) c := f
    obtain ⟨r⟩ := return_flow N h (g.contract k q hk)
    have u := cost c r
    exact ⟨u,by rw [g.cardinal k]; exact bound _ u⟩
  refine ⟨routed,fun _ pos f => throughput (by unfold period; omega) ?_ pos f⟩
  exact fun c x => (routed c x).2

end ShiftNet.Long
#print axioms ShiftNet.Long.lift_graph
