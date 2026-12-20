import LongCode

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long.Base

variable {n : ℕ} (g : Base n) (k : ℕ)
variable {I P : Type} (s : I × Bool ↪ Fin n)
variable {N : Network (Fin n) Bool} {m : Send (Fin n) ℤ Bool P} (S : Schedule N m)
variable (π : Equiv.Perm (Fin n))
variable (good : ∀ e : Old n P, fromOld e = toOld N e ∨ g.adj (fromOld e) (toOld N e))

theorem output (cut : Ticket n I (Old n P) → Prop) (x : Fin n) (b : Bool)
    (inputs : ∀ j, g.ready k s S π good cut x (fun A _ z => matrix s S π b A z x j))
    (packets : ∀ e, cut (.inr (b,e))) (j : Fin n) :
    g.ready k s S π good cut x
      (fun A _ z => S.exchange (matrix s S π b A z) x j) := by
  apply g.evaluate k s S π good cut x b inputs (S.decode j x)
  refine Recipe.mono _ ?_ (S.done j x)
  rintro e ⟨u,hu⟩
  exact ⟨by simp [hu],packets e⟩

theorem second (cut : Ticket n I (Old n P) → Prop)
    (inputs : ∀ i j, cut (.inl ((i,false),j))) (packets : ∀ e, cut (.inr (false,e)))
    (x j : Fin n) :
    g.ready k s S π good cut x (fun A _ z => matrix s S π true A z x j) :=
  g.output k s S π good cut x false (g.first k s S π good cut inputs x) packets (π.symm j)

variable [Fintype P]

theorem initial (b : Bool) (e : Old n P) :
    ∀ i j, level (I:=I) S (.inl ((i,false),j)) < level (I:=I) S (.inr (b,e)) := by
  intro i j; simp [level]

theorem packet (b : Bool) (e : Old n P) :
    g.ready k s S π good (fun f => level S f < level (I:=I) S (.inr (b,e)))
      e.2.1 (payload s S π (.inr (b,e))) := by
  cases h : S.time e with
  | none =>
    simp only [payload,h,ite_true]
    exact .zero
  | some t =>
    let cut := fun f => level (I:=I) S f < level (I:=I) S (.inr (b,e))
    have avail : ∀ j, g.ready k s S π good cut e.2.1
        (fun A _ z => matrix s S π b A z e.2.1 j) := by
      cases b
      · exact g.first k s S π good cut (initial S false e) e.2.1
      exact g.second k s S π good cut (initial S true e)
        (fun f => by have := before S f; simp [cut,level]; omega) e.2.1
    have emit := g.evaluate k s S π good cut e.2.1 b avail (S.emit e t h) (by
      refine Recipe.mono _ ?_ (S.ready e t h)
      rintro f ⟨u,hu,lt⟩
      refine ⟨by simp [hu],?_⟩
      simp [cut,level,h,hu,lt])
    simp only [S.packet] at emit
    simpa only [payload,h,reduceCtorEq,↓reduceIte] using emit

theorem correct (pair : ∀ i, π (s (i,false)) = s (i,true)) :
    Valid (g.put k s false) (g.put k s true) (g.trips k s fromOld (toOld N) good)
      (payload s S π) (level S) := by
  have eq (i : I) (j : Fin n) :
      payload s S π (.inl ((i,true),j)) = data (i,j) := by
    funext A _ z
    simp only [payload,matrix,↓reduceIte,data,← pair i,S.permute,row_at]
  constructor
  · rintro (⟨⟨i,b⟩,j⟩|⟨b,e⟩)
    · cases b
      · exact .input (i,j) rfl
      let cut := fun f => level (I:=I) S f < level S (.inl ((i,true),j))
      have p (b : Bool) (e : Old n P) : cut (.inr (b,e)) := by
        have := before S e
        cases b <;> simp [cut,level] <;> omega
      exact g.output k s S π good cut (s (i,true)) true
        (g.second k s S π good cut (by intro u v; simp [cut,level]) (p false) _)
        (p true) j
    exact g.packet k s S π good b e
  rintro ⟨i,j⟩
  rw [← eq i j]
  exact .received (Sum.inl ((i,true),j) : Ticket n I (Old n P)) rfl trivial

include S in
theorem serve [Fintype I] (hn : 0 < n) (hk : 0 < k) (pair : ∀ i, π (s (i,false)) = s (i,true))
    {q : ℕ} (cap : ∀ x y, N.load P x y ≤ q)
    (same : ∀ x y, g.adj x y ↔ N.adjacent x y) :
    Service (g.link k) (g.put k s false) (g.put k s true) (n + 2*q) := by
  have l (e : Old n P) : fromOld e = toOld N e ∨ g.adj (fromOld e) (toOld N e) := by
    by_cases h : fromOld e = toOld N e
    · exact .inl h
    exact .inr ((same _ _).mpr ⟨h,e.1,.inl rfl⟩)
  obtain ⟨a,sep⟩ := ShiftNet.Orders.residues cap
  exact ⟨_,inferInstance,_,_,_,g.correct k s S π l pair,
    g.execute k s fromOld (toOld N) l hn hk a sep (level S)⟩

end ShiftNet.Long.Base
#print axioms ShiftNet.Long.Base.correct
#print axioms ShiftNet.Long.Base.serve
