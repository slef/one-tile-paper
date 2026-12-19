import QuarterTurns.RunGuard

/-! Read the permission bits along a column or a row of the very
same bar plane on which the transmitted bit is read. -/
namespace QuarterTurns.Circuit.Layout.VertexTests
open Function Parameters Layers Position Guard Book Read
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
attribute [local simp] Layout.high_zero
noncomputable section
open scoped Classical

/-- Turn periodic permissions into the two private functions in a probe.
Only their variation matters, so each needs just one Boolean input. -/
theorem probe_of_flags {q : ℕ} (S : ℤ → Prop) (p : Cell → Flags)
    (periodic : ∀ x (y z : ℤ), (y : ZMod q) = z → p (x,y) = p (x,z))
    (seen : ∀ x j, ∃ y, p (x,y) j = true)
    (exclude : ∀ x y, S x → exclusive (p (x,y)))
    (planes : ∃ U, Respects (fun z : Cell => (S z.1,p z)) U) :
    Probe.Test q S := by
  choose r hr using (fun i : ZMod q => ZMod.intCast_surjective i)
  let f (j : Bool) (x : ℤ) (i : ZMod q) (k : Bool) := p (x,r i) j && k
  have act (j x i) : Frame.Active (f j x i) ↔ p (x,r i) j = true := by
    constructor
    · rintro ⟨k,l,ne⟩
      by_contra no
      simp [f,Bool.eq_false_iff.mpr no] at ne
    · intro yes
      exact ⟨false,true,by simp [f,yes]⟩
  refine ⟨Bool,Bool,Bool,Bool,f false,f true,?_,?_,?_⟩
  · intro x
    have both (j) : ∃ i, Frame.Active (f j x i) := by
      obtain ⟨y,h⟩ := seen x j
      exact ⟨y,(act _ _ _).mpr (by rw [periodic x _ y (hr y)]; exact h)⟩
    exact ⟨both false,both true⟩
  · rintro x hx i ⟨e,g⟩
    exact exclude x (r i) hx ⟨(act _ _ _).mp e,(act _ _ _).mp g⟩
  · obtain ⟨U,hu⟩ := planes
    intro k l
    refine ⟨U,hu.factor ?_⟩
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    change S x = S x' at a
    simp only [Probe.record,f,periodic x _ y (hr y),periodic x' _ y' (hr y'),a,b]

variable (N : ℕ) (l : List Shape) [NeZero N]
def orient (s : Bool) (z : Cell) := if s then z else z.swap

theorem line_at (s : Bool) (r : A N l) (x : ℤ) (v : Digit (Pos.period N s)) :
    ∃ i : ℤ, pos N l r (orient s (x,0)) - Pos.line N l s v =
      pos N l r (orient s (x,i)) := by
  obtain ⟨i,hi⟩ := on_line N l s r v
  refine ⟨i,?_⟩
  have step (z t : Cell) :
      pos N l r (z+t) = pos N l r z - pos N l r 0 + pos N l r t := by
    have core : Core.plane N (P N) (Q N) (z+t) =
        Core.plane N (P N) (Q N) z + Core.plane N (P N) (Q N) t := by
      simp [Core.plane,high_add,add_comm]
    have zero : Core.plane N (P N) (Q N) 0 = 0 := by simp [Core.plane,Prod.ext_iff]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change Core.plane _ _ _ _ = Core.plane _ _ _ _ - Core.plane _ _ _ _ + Core.plane _ _ _ _
      rw [zero,sub_zero,core]
    · exact (sub_add_cancel _ _).symm
    · exact (sub_add_cancel _ _).symm
  rw [show orient s (x,i) = orient s (x,0) + along s i by
    cases s <;> simp [orient,along],step,← hi]
  rw [← add_sub_assoc,sub_add_cancel]

variable {a : W N l → Data N l} {d : W N l → D N l}
    (tests : runGuards N l a d) (live : Live N l (Labels N l) a)
    (dep : Factors (Layout.read N l none) (fun w => F N l (Labels N l) (a w)))
    (act : Active N l d)

include tests live dep act in
theorem probe_at (s : Bool) (r : A N l) (S : ℤ → Prop)
    (ex : ∀ x y, S x → exclusive (flags N l (a (pos N l r (orient s (x,y)))) s))
    (bars : ∃ U, Respects (fun z : Cell =>
      (S z.1,flags N l (a (pos N l r (orient s z))) s)) U) :
    Probe.Test (Pos.period N s) S := by
  refine probe_of_flags S (fun z => flags N l (a (pos N l r (orient s z))) s) ?_ ?_ ex bars
  · intro x y z he
    apply on_plane N l (retain N s) dep live (tests.1 s) r
    cases s
    · change (y : ZMod (P N)) = z at he
      simp [retain,orient,Core.plane,reduce,he]
    · change (y : ZMod (Q N)) = z at he
      simp [retain,orient,Core.plane,reduce,he]
  · intro x j
    obtain ⟨v,hv⟩ := permitted N l tests live dep act s j (pos N l r (orient s (x,0)))
    obtain ⟨i,hi⟩ := line_at N l s r x v
    rw [hi] at hv
    exact ⟨i,hv⟩

end
end QuarterTurns.Circuit.Layout.VertexTests
