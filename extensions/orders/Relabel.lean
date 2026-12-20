import Degree

noncomputable section
open Finset
open scoped Classical
namespace ShiftNet.Orders

variable {V C Y L P K : Type} [CommRing K] {N : Network V C}


variable {Z : Type} (A : Cover N Y L) (e : Y ≃ Z)

def transport : Rings (A.host ∘ e.symm) where
  next := e.permCongr A.ring.next
  same := by intro z; simp [Equiv.permCongr_apply,A.ring.same]
  reach := by
    intro Q st x y he hx
    have inc : ∀ w, Q (e w) → Q (e (A.ring.next w)) := by
      intro w hw
      simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using st (e w) hw
    simpa using A.ring.reach _ inc (e.symm x) (e.symm y) he (by simpa)

def rename : Cover N Z L where
  host := A.host ∘ e.symm
  ring := transport A e
  mate := e.permCongr A.mate
  invol := by intro z; simp [Equiv.permCongr_apply,A.invol]
  port v c := e (A.port v c)
  here := by intros; simp [A.here]
  there := by intros; simp [Equiv.permCongr_apply,A.there]
  label := A.label ∘ e.symm
  seat v i := e (A.seat v i)
  atHost := by intros; simp [A.atHost]
  restore := by intro y; simp [A.restore]

theorem rename_link (b : Bool) (x : Y) :
    (rename A e).graph.link b (e x) = e (A.graph.link b x) := by
  cases b <;> simp [Cover.graph,rename,transport,Equiv.permCongr_apply]

theorem rename_adj (x y : Y) :
    (rename A e).graph.adjacent (e x) (e y) ↔ A.graph.adjacent x y := by
  simp [Network.adjacent,rename_link]

theorem rename_size (x : Y) :
    ((rename A e).graph.neighbors (e x)).card = (A.graph.neighbors x).card := by
  have hh : (rename A e).graph.neighbors (e x) = (A.graph.neighbors x).image e := by
    ext z
    obtain ⟨y,rfl⟩ := e.surjective z
    simp [Network.mem_neighbors,rename_adj]
  rw [hh,card_image_of_injective _ e.injective]

end ShiftNet.Orders

#print axioms ShiftNet.Orders.transport
#print axioms ShiftNet.Orders.rename
#print axioms ShiftNet.Orders.rename_link
#print axioms ShiftNet.Orders.rename_adj
#print axioms ShiftNet.Orders.rename_size
