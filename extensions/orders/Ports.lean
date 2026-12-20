import SeparatePorts

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


abbrev Port (V C : Type) (r : ℕ) := (V × C) ⊕ Fin r
abbrev Even (V C : Type) (r : ℕ) := Port V C r × Bool
abbrev Seats (C : Type) (r : ℕ) := (C ⊕ Fin r) × Bool

variable {r : ℕ} (v₀ : V) (c₀ : C) (N : Network V C)

def owner (v₀ : V) : Port V C r → V := Sum.elim Prod.fst (fun _ => v₀)

def shuttle : Equiv.Perm (Port V C r) :=
  Equiv.sumCongr
    (show Equiv.Perm (V × C) from
      ⟨fun x => (N.link x.2 x.1,x.2),fun x => ((N.link x.2).symm x.1,x.2),
        by rintro ⟨v,c⟩; simp,by rintro ⟨v,c⟩; simp⟩)
    (Equiv.refl _)

theorem stationary (z : Port V C r) (h : owner v₀ (shuttle N z) = owner v₀ z) :
    shuttle N z = z := by
  rcases z with ⟨v,c⟩|i
  · exact congrArg (fun x => (Sum.inl (x,c) : Port V C r)) (show N.link c v = v from h)
  rfl

def position (v : V) : C ⊕ Fin r → Port V C r
  | .inl c => .inl (v,c)
  | .inr i => if v = v₀ then .inr i else .inl (v,c₀)

def mark : Port V C r → C ⊕ Fin r
  | .inl (_,c) => .inl c
  | .inr i => .inr i

variable [Fintype C] [Fintype V]

omit [Fintype V] in
theorem many (h : 3 ≤ Fintype.card C) :
    Plenty (owner v₀ : Port V C r → V) := by
  intro v
  let f : C → Port V C r := fun c => .inl (v,c)
  have hi : Function.Injective f := by intro i j e; exact (Prod.mk.inj (Sum.inl.inj e)).2
  refine ⟨univ.image f,by rw [card_image_of_injective _ hi,card_univ]; exact h,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rfl

def evenCover (r : ℕ) : Cover N (Even V C r) (Seats C r) where
  host z := owner v₀ z.1
  ring := loops (owner v₀) (rings _)
  mate := pair (owner v₀) (rings _) (shuttle N)
  invol := twice _ _ _
  port v c := (.inl (v,c),false)
  here _ _ := rfl
  there v c := (rings (owner v₀ : Port V C r → V)).same (.inl (N.link c v,c))
  label y := (mark y.1,y.2)
  seat v i := (position v₀ c₀ v i.1,i.2)
  atHost := by
    rintro v ⟨c|i,z⟩
    · rfl
    by_cases e : v = v₀ <;> simp [position,owner,e]
  restore := by
    rintro ⟨(⟨v,c⟩|i),z⟩
    · rfl
    simp [position,owner,mark]


theorem alternates (b : Bool) (z : Even V C r) :
    ((evenCover v₀ c₀ N r).graph.link b z).2 = !z.2 := by
  rcases z with ⟨x,_ | _⟩ <;> cases b <;> rfl

theorem colors {x y : Even V C r} (h : (evenCover v₀ c₀ N r).graph.adjacent x y) :
    x.2 ≠ y.2 := by
  obtain ⟨_,b,e|e⟩ := h
  · rw [← e,alternates]; cases x.2 <;> decide
  rw [← e,alternates]; cases y.2 <;> decide

theorem cubic (h : 3 ≤ Fintype.card C) (z : Even V C r) :
    ((evenCover v₀ c₀ N r).graph.neighbors z).card = 3 := by
  obtain ⟨a,b,c⟩ := distinct (owner v₀) (rings _) (shuttle N) (many v₀ h)
    (stationary v₀ N) z
  exact (evenCover v₀ c₀ N r).three z Prod.snd (alternates v₀ c₀ N) a b c

end ShiftNet.Orders

#print axioms ShiftNet.Orders.stationary
#print axioms ShiftNet.Orders.many
#print axioms ShiftNet.Orders.evenCover
#print axioms ShiftNet.Orders.alternates
#print axioms ShiftNet.Orders.colors
#print axioms ShiftNet.Orders.cubic
