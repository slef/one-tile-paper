import QuarterTurns.Control

/-! Drop selected free window digits in an activity test. Moving
the target by its missing offset lets the basic equation recover the
digit, even when the remaining window coordinates have carries. -/
namespace QuarterTurns.WindowTest
open Function Channel Lift
open scoped Classical
noncomputable section
variable {W B D V Q T : Type} [AddCommGroup W] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup V] [AddCommGroup Q] {w : B → W}

structure Slot (w : B → W) (V : Type) [AddCommGroup V] where
  read : B →+ V
  put : V →+ B
  move : V → W
  zero : move 0 = 0
  back : ∀ v, read (put v) = v
  add : ∀ b, read b = 0 → ∀ v, w (b + put v) = w b + move v

namespace Slot
variable (s : Slot w V) (π : D →+ Q) (r : T → W × Q)

def shift (a : ↥s.read.ker × Monitor.Fiber π r) : W × D :=
  (w a.1.val + (r a.2.val.1).1,a.2.val.2)

variable {E : Set (W × D)} (base : Exact E (offsets w 0))

def result (z : W) (i : T) : Q × V :=
  ((r i).2 + π (output base (z - (r i).1)), s.read (record base (z - (r i).1)).1)

theorem member (z : W) (v : V) (d : D) (a : ↥s.read.ker × Monitor.Fiber π r) :
    (z-s.move v,d) - s.shift π r a ∈ E ↔
      a.1.val + s.put v = (record base (z - (r a.2.val.1).1)).1 ∧
      d - a.2.val.2 = output base (z - (r a.2.val.1).1) := by
  rw [← basic base]
  change (z-s.move v-(w a.1.val + (r a.2.val.1).1),d-a.2.val.2) ∈ E ↔ _
  rw [s.add _ a.1.property,show z-s.move v-(w a.1.val + (r a.2.val.1).1) =
    z-(r a.2.val.1).1-(w a.1.val+s.move v) by abel]

theorem determines {z : W} {v : V} {d : D} {a : ↥s.read.ker × Monitor.Fiber π r}
    (h : (z-s.move v,d) - s.shift π r a ∈ E) :
    s.result π r base z a.2.val.1 = (π d,v) := by
  obtain ⟨eq,e⟩ := (s.member π r base z v d a).mp h
  refine Prod.ext ?_ ?_
  · change (r a.2.val.1).2 + π (output base _) = _
    rw [← e,map_sub,a.2.property,add_sub_cancel]
  · change s.read (record base _).1 = v
    rw [← eq,map_add,s.back,show s.read a.1.val = 0 from a.1.property,zero_add]

theorem realize (pass : ∀ z, Bijective (s.result π r base z)) :
    Exact E (s.shift π r) := by
  rintro ⟨z,d⟩
  obtain ⟨i,hi⟩ := (pass z).2 (π d,0)
  obtain ⟨hd,hb⟩ := Prod.mk.inj hi
  let a : ↥s.read.ker × Monitor.Fiber π r :=
    (⟨(record base (z-(r i).1)).1,hb⟩,⟨(i,d-output base (z-(r i).1)),by
      change π (d-output base (z-(r i).1)) = (r i).2
      rw [map_sub,← hd,add_sub_cancel_right]⟩)
  have read (u) : (z,d) - s.shift π r u ∈ E ↔
      u.1.val = (record base (z - (r u.2.val.1).1)).1 ∧
      d - u.2.val.2 = output base (z - (r u.2.val.1).1) := by
    simpa [s.zero] using s.member π r base z 0 d u
  refine ⟨a,(read a).mpr ⟨rfl,sub_sub_cancel _ _⟩,fun u hu => ?_⟩
  have eq := (pass z).1 ((s.determines π r base (z := z) (v := 0) (d := d)
    (a := u) (by simpa [s.zero] using hu)).trans hi.symm)
  obtain ⟨e,g⟩ := (read u).mp hu
  rw [eq] at e g
  exact Prod.ext (Subtype.ext e) (Subtype.ext (Prod.ext eq (by
    change u.2.val.2 = d - output base (z - (r i).1)
    rw [← g,sub_sub_cancel])))

variable [Fintype B] [Fintype D] [Fintype T]

def test := Ordinary.imageOf (s.shift π r)

theorem nonempty [Nonempty T] (onto : Surjective π) : (s.test π r).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨d,h⟩ := onto (r i).2
  have : Nonempty (Monitor.Fiber π r) := ⟨⟨(i,d),h⟩⟩
  exact Ordinary.imageOf_nonempty _

theorem decode [Fintype V] [Fintype Q] (onto : Surjective π)
    (size : Fintype.card T = Fintype.card (Q × V))
    (pass : Exact E (fun a : ↥(s.test π r) => a.val)) (z : W) :
    Bijective (s.result π r base z) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,size⟩
  rintro ⟨q,v⟩
  obtain ⟨d,rfl⟩ := onto q
  obtain ⟨⟨u,hu⟩,hit⟩ := (pass (z-s.move v,d)).exists
  let _ : DecidableEq (W × D) := Classical.typeDecidableEq _
  unfold test Ordinary.imageOf at hu
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨a.2.val.1,s.determines π r base hit⟩

end Slot
end
end QuarterTurns.WindowTest
