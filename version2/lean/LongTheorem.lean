import LongLift

noncomputable section
open Real Filter
namespace ShiftNet.Long

/-- The stretch is a fixed function of n, independent of δ and ε.  Thus the
girth estimate holds along the very same family as the throughput bound. -/
def HighGirth (ε : ℝ) :=
  ∃ L C : ℝ, 0 < L ∧ 0 < C ∧
    (∀ᶠ n : ℕ in atTop, 2 ∣ n →
      0 < period L (1/2+ε/2) n ∧ n ≤ order n (width n) ∧
      LeafInstance n (width n) (period L (1/2+ε/2) n) (1/2-ε) C) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (order n (width n):ℝ) ^ (1-δ) ≤ (width n:ℝ)+2 ∧
      log (order n (width n):ℝ) ≤ (2 + log (log (n:ℝ))) * log n

theorem high_girth {ε : ℝ} (pos : 0 < ε) (small : ε < 1/2) : HighGirth ε := by
  let a : ℝ := 1/2+ε/2
  let b : ℝ := 1/2-ε
  have ha : 1/2 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith
  have gap : a+b < 1 := by unfold a b; linarith
  obtain ⟨L,hL,base⟩ := Orders.all_orders ha
  have charge := separation (by linarith : 0 ≤ a) hb gap hL
  refine ⟨L,factor L b,hL,by unfold factor; positivity,?_,fun _ hd => ?_⟩
  · filter_upwards [base,charge,enough (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop 1]
      with n graph sep scale hn
    intro ev
    obtain ⟨N,g,_,d,u⟩ := graph
    obtain ⟨P,hp,m,S,_,_,cap,_⟩ := d
    obtain ⟨s,perm,pair,cost⟩ := u
    exact ⟨by unfold period; omega,(size n (width n)).1,
      lift_graph N (g.2 ev).1 hn scale.1 scale.2.1 s perm pair cost S cap sep⟩
  exact (enough hd).mono fun _ h => h.2.2

end ShiftNet.Long
#print axioms ShiftNet.Long.high_girth
