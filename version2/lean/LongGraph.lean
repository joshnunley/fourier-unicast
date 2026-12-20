import LongEdges

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Long.Base
variable {n : ℕ} (g : Base n) (k : ℕ)

abbrev Track := g.Edge × Fin (k+1)
abbrev Node := (Fin n × Bool) ⊕ g.Track k

def port {x y : Fin n} (h : g.adj x y) : g.Track k :=
  (g.rail h, if x < y then 0 else Fin.last k)

def tap (x : Fin n) := g.port k (g.chosen x)

def side (a : g.Track k) : Fin n :=
  if a.2 = Fin.last k then a.1.val.2 else a.1.val.1

def owner : g.Node k → Fin n
  | .inl (x,_) => x
  | .inr a => g.side k a

theorem side_port (hk : 0 < k) {x y} (h : g.adj x y) :
    g.side k (g.port k h) = x := by
  have he : (0 : Fin (k+1)) ≠ Fin.last k := by intro e; have := congrArg Fin.val e; simp at this; omega
  by_cases l : x < y <;> simp [side,port,rail,l,he]

def join (x : Fin n) (b : Bool) (a : g.Track k) :=
  if b then a = g.tap k x else ∃ y, ∃ h : g.adj x y, a = g.port k h

def link : g.Node k → g.Node k → Prop
  | .inl _, .inl _ => False
  | .inl (x,b), .inr a => g.join k x b a
  | .inr a, .inl (x,b) => g.join k x b a
  | .inr (e,i), .inr (f,j) =>
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

def near (x : g.Node k) := univ.filter (g.link k x)

@[simp] theorem mem_near {x y} : y ∈ g.near k x ↔ g.link k x y := by simp [near]

theorem link_symm {x y} : g.link k x y → g.link k y x := by
  rcases x with ⟨x,b⟩|⟨e,i⟩ <;> rcases y with ⟨y,c⟩|⟨f,j⟩ <;> simp [link,eq_comm,or_comm]

theorem link_ne {x y} (h : g.link k x y) : x ≠ y := by
  rintro rfl
  rcases x with ⟨x,b⟩|⟨e,i⟩ <;> simp [link] at h

theorem leaf (x : Fin n) :
    g.near k (.inl (x,true)) = {Sum.inr (g.tap k x)} := by
  ext y
  rcases y with ⟨y,c⟩|a <;> simp [link,join]

theorem cardinal : Fintype.card (g.Node k) = 2*n + (3*n/2)*(k+1) := by
  have h := g.num_edges
  have z : Fintype.card g.Edge = 3*n/2 := by omega
  simp only [Node,Track,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,z,Nat.mul_comm n 2]

theorem root_degree (x : Fin n) : (g.near k (.inl (x,false))).card ≤ 3 := by
  let Y := {y // g.adj x y}
  let f (y : Y) : g.Node k := .inr (g.port k y.property)
  have h : g.near k (.inl (x,false)) ⊆ univ.image f := by
    rintro (⟨z,b⟩|a) ha
    · simp [link] at ha
    · simp only [mem_near,link,join,Bool.false_eq_true,↓reduceIte] at ha
      obtain ⟨y,h,rfl⟩ := ha
      exact mem_image.mpr ⟨⟨y,h⟩,mem_univ _,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by
    rw [card_univ,show Fintype.card Y = 3 by rw [Fintype.card_subtype,g.degree]]))

theorem join_side (hk : 0 < k) {x b a} (h : g.join k x b a) : g.side k a = x := by
  unfold join at h
  split at h
  · rw [h]; exact g.side_port k hk _
  obtain ⟨y,r,rfl⟩ := h
  exact g.side_port k hk _

def prev (e : g.Edge) (i : Fin (k+1)) : g.Node k :=
  if h : 0 < i.val then .inr (e,⟨i.val-1,by omega⟩) else .inl (e.val.1,false)

def next (e : g.Edge) (i : Fin (k+1)) : g.Node k :=
  if h : i.val < k then .inr (e,⟨i.val+1,by omega⟩) else .inl (e.val.2,false)

theorem port_end {x y} (h : g.adj x y) :
    Sum.inl (x,false) = g.prev k (g.port k h).1 (g.port k h).2 ∨
    Sum.inl (x,false) = g.next k (g.port k h).1 (g.port k h).2 := by
  by_cases l : x < y
  · left; simp [port,rail,l,prev]
  · right; simp [port,rail,l,next]

theorem internal (hk : 0 < k) (e : g.Edge) (i : Fin (k+1)) {y}
    (h : g.link k (.inr (e,i)) y) :
    y = g.prev k e i ∨ y = g.next k e i ∨ y = .inl (g.side k (e,i),true) := by
  rcases y with ⟨x,b⟩|⟨f,j⟩
  · cases b
    · simp [link,join] at h
      obtain ⟨y,l,z⟩ := h
      have u := g.port_end k l
      rw [← z] at u
      exact u.imp_right Or.inl
    · exact .inr (.inr (by rw [g.join_side k hk (b:=true) (x:=x) h]))
  · change e = f ∧ _ at h
    obtain ⟨rfl,r|r⟩ := h
    · right; left
      rw [next,dite_eq_left (by omega)]
      exact congrArg (fun t => Sum.inr (e,t)) (Fin.ext r.symm)
    · left
      rw [prev,dite_eq_left (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)

theorem max_degree (hk : 0 < k) (x : g.Node k) : (g.near k x).card ≤ 3 := by
  rcases x with ⟨x,_|_⟩|⟨e,i⟩
  · exact g.root_degree k x
  · rw [g.leaf]; simp
  let a := g.prev k e i
  let b := g.next k e i
  let c : g.Node k := .inl (g.side k (e,i),true)
  have sub : g.near k (.inr (e,i)) ⊆ {a,b,c} := by
    intro y hy
    simpa only [mem_insert,mem_singleton] using g.internal k hk e i (g.mem_near k |>.mp hy)
  apply (card_le_card sub).trans
  have u := card_insert_le a {b,c}
  have v := card_insert_le b {c}
  rw [card_singleton] at v
  omega

def color : g.Node k → Bool
  | .inl _ => false
  | .inr (_,i) => decide (i.val % 2 = 0)

theorem port_color (ev : 2 ∣ k) {x y} (h : g.adj x y) :
    g.color k (.inr (g.port k h)) = true := by
  unfold port
  split <;> simp [color,Nat.mod_eq_zero_of_dvd ev]

theorem join_color (ev : 2 ∣ k) {x b a} (h : g.join k x b a) :
    g.color k (.inr a) = true := by
  unfold join at h
  split at h
  · rw [h]; exact g.port_color k ev _
  obtain ⟨y,r,rfl⟩ := h
  exact g.port_color k ev _

theorem bipartite (ev : 2 ∣ k) {x y} (h : g.link k x y) : g.color k x ≠ g.color k y := by
  rcases x with ⟨x,b⟩|⟨e,i⟩ <;> rcases y with ⟨y,c⟩|⟨f,j⟩
  · contradiction
  · rw [g.join_color k ev (x:=x) (b:=b) (a:=(f,j)) h]; simp [color]
  · rw [g.join_color k ev (x:=y) (b:=c) (a:=(e,i)) h]; simp [color]
  simp only [link] at h
  simp [color]
  omega

end ShiftNet.Long.Base

#print axioms ShiftNet.Long.Base.cardinal
#print axioms ShiftNet.Long.Base.max_degree
#print axioms ShiftNet.Long.Base.bipartite
