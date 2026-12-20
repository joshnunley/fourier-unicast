import DeliveryTheorem
import Sharp
import EdgeCap

open Filter Real
namespace ShiftNet.Orders
open ShiftNet.Mixing

theorem upper_exponent {d a : ℝ} (hd : 3 ≤ d) (ha : 1/2 < a) : a ∈ Achievable d := by
  obtain ⟨L,hL,z⟩ := unified_upper ha
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [z] with n h
  obtain ⟨M,_,_,_,_,g,u⟩ := h
  refine ⟨links M,⟨g.symm,g.simple,fun i => (g.degree i).trans hd⟩,ℚ,inferInstance,1,by decide,?_⟩
  simpa only [Nat.cast_one,mul_one] using (u ℚ).1

/-- Infimum for every sufficiently large size and for an arbitrary unbounded
subsequence. This does not assert attainment of the endpoint. -/
theorem logarithmic_exponent (law : LowerLaw) {d : ℝ} (hd : 3 ≤ d) :
    IsGLB (Achievable d) (1/2) ∧ IsGLB (AlongSequence d) (1/2) :=
  sharp_exponent law (by linarith) (fun _ h => upper_exponent hd h)

theorem upper_edge_exponent {d a : ℝ} (hd : 3 ≤ d) (ha : 1/2 < a) : a ∈ MaxLoad d := by
  obtain ⟨L,hL,z⟩ := unified_upper ha
  refine ⟨L,hL,?_⟩
  filter_upwards [z] with n h
  obtain ⟨M,_,_,⟨P,pf,m,S,_,_,cap,_⟩,_,g,_⟩ := h
  refine ⟨links M,⟨g.symm,g.simple,fun i => (g.degree i).trans hd⟩,ℚ,inferInstance,1,by decide,?_⟩
  simpa only [Nat.cast_one,mul_one] using implement_edges ℚ S cap

/-- The shared-undirected-edge capacity exponent is also sharp. -/
theorem maximum_exponent (law : LowerLaw) {d : ℝ} (hd : 3 ≤ d) :
    IsGLB (MaxLoad d) (1/2) ∧ IsGLB (MaxLoadSubsequence d) (1/2) := by
  have inc : MaxLoad d ⊆ MaxLoadSubsequence d := by
    rintro _ ⟨L,hL,z⟩
    exact ⟨L,hL,z.frequently⟩
  have lower {a : ℝ} (h : a ∈ MaxLoadSubsequence d) : 1/2 ≤ a :=
    sequence_bound law (by linarith : 1 ≤ d) (edge_to_sequence (by linarith) h)
  exact ⟨⟨fun _ h => lower (inc h),
    fun _ z => le_of_forall_gt_imp_ge_of_dense (fun _ hx => z (upper_edge_exponent hd hx))⟩,
    ⟨fun _ h => lower h,
      fun _ z => le_of_forall_gt_imp_ge_of_dense (fun _ hx => z (inc (upper_edge_exponent hd hx)))⟩⟩

end ShiftNet.Orders

#print axioms ShiftNet.Orders.upper_exponent
#print axioms ShiftNet.Orders.logarithmic_exponent
#print axioms ShiftNet.Orders.upper_edge_exponent
#print axioms ShiftNet.Orders.maximum_exponent
