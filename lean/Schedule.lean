import Recipe

/-! The time of each tape entry is either absent or a single natural number. Every send uses strictly earlier packets. All groups use the same local expressions. -/

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet
variable {V C P : Type} {N : Network V C} {m : Send V ℤ C P}

def first (N : Network V C) (m : Send V ℤ C P) (e : Event V C P) : Option ℕ :=
  if h : ∃ t, available N m (t+1) e then some (Nat.find h) else none

lemma first_before {t : ℕ} (e : Event V C P) (h : available N m t e) :
    ∃ u, first N m e = some u ∧ u < t := by
  cases t with
  | zero => contradiction
  | succ t =>
    have y : ∃ u, available N m (u+1) e := ⟨t,h⟩
    exact ⟨Nat.find y,by rw [first,dif_pos y],Nat.lt_succ_of_le (Nat.find_min' y h)⟩

lemma first_ready {e : Event V C P} {t : ℕ} (h : first N m e = some t) :
    Buildable N m (fun f => ∃ u, first N m f = some u ∧ u < t) e.2.1 (entry m e) := by
  unfold first at h
  split at h
  next y =>
    have e₁ := Option.some.inj h
    subst t
    exact Buildable.mono (Nat.find_spec y) first_before
  next => contradiction

variable [Fintype V]

structure Schedule (N : Network V C) (m : Send V ℤ C P) where
  time : Event V C P → Option ℕ
  emit : ∀ e t, time e = some t → Recipe V C P
  decode : V → V → Recipe V C P
  ready : ∀ e t h,
    (emit e t h).allowed N (fun f => ∃ u, time f = some u ∧ u < t) e.2.1
  done : ∀ v w, (decode v w).allowed N (fun e => ∃ t, time e = some t) w
  packet : ∀ (A : Type) [AddCommGroup A] e t h,
    (emit e t h).value (specialize A m) e.2.1 = entry (specialize A m) e
  recover : ∀ (A : Type) [AddCommGroup A] v w,
    (decode v w).value (specialize A m) w = fun x => x v w

theorem schedule (ok : AllPairs N m) : Nonempty (Schedule N m) := by
  have tx (e : Event V C P) (t : ℕ) (h : first N m e = some t) := first_ready h
  have rx (v w : V) : Buildable N m (fun e => ∃ t, first N m e = some t) w
      (fun x => x v w) := by
    obtain ⟨t,a⟩ := (ok v w).time
    apply a.mono
    intro e he
    obtain ⟨u,hu,_⟩ := first_before e he
    exact ⟨u,hu⟩
  unfold Buildable at tx rx
  choose send hs es using tx
  choose get hg eg using rx
  refine ⟨first N m,send,get,hs,hg,?_,?_⟩
  · intro A _ e t h
    rw [Recipe.transfer,es]
    rfl
  · intro A _ v w
    rw [Recipe.transfer,eg,input_value]

end ShiftNet

#print axioms ShiftNet.first
#print axioms ShiftNet.first_before
#print axioms ShiftNet.first_ready
#print axioms ShiftNet.Schedule
#print axioms ShiftNet.schedule
