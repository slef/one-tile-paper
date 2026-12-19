import QuarterTurns.MaskSignals

/-! Specialize the traced readout to the full input instance. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift WindowTest.Slot
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
open Bundle Copies Mask
variable {G I J K : Type} [AddCommGroup G] (M : Layer G I J K) (E : Set G)

abbrev tracing : VertexTests.Request N l :=
  fun a d => requirements N l a d ∧ FollowsEither M E (pos N l) a

abbrev Traced := System N l (Pos.tests N l) (fun u : Empty => u.elim)
  (fun u : Empty => u.elim) (fun u : Empty => u.elim) (tracing N l M E)

theorem trace_read (h : Constrained (win N l) (spin N l) (reply N l)
    (accept N l) (tests N l) (limits N l) (varAt N l) (deniedAt N l)
    (pos N l) (fun _ _ => True) (fun a d =>
      demand N l a d ∧ Live N l (VertexTests.Labels N l) a ∧ FollowsEither M E (pos N l) a)) :
    Traced N l M E := by
  obtain ⟨S,base,a,check,ok,rules,⟨need,live,dep⟩,planes⟩ := h
  have aff := affine_of_cover N l (VertexTests.Labels N l) base
    (fun z => a (Bundle.origin base z))
    (Book.together N l (Values N) (additional N l (requirements N l)))
    (fun g => check (.inl g)) (fun w => (ok (Bundle.origin base w)).1)
    (fun g => rules (.inl g)) need live
  refine ⟨S,base,a,check,ok,rules,⟨?_,live,aff⟩,planes⟩
  rintro (_|g)
  · exact ⟨(need none).1,(need none).2.1,(need none).2.2,dep⟩
  · exact need (some g)

theorem traced_decodes (h : Traced N l M E) :
    Decodes M E (N,l) ∨ Decodes M (M.turn ⁻¹' E) (N,l) := by
  have enhanced := augment N l _ _ _ (tracing N l M E) (fun _ _ e => e.1.1.1) h
  obtain ⟨b,hb,dec⟩ := VertexTests.read N l _ _ _ _ _ enhanced
  obtain ⟨r,atV,eq,bars,planes,a,d,loc,⟨lock,⟨req,dep⟩,act⟩,live,fac,hr⟩ := hb
  have sig := dec.signals (recover_checks N l
    ⟨r,atV,eq,bars,planes,a,d,loc,⟨lock,req,act⟩,live,fac,hr⟩ dec)
  have visible (v z j) (inc : (net N l).incident v j) :
      bit N l (a (pos N l (loc v) z)) j ↔ b z j := by
    rw [← hr]; exact eq v z j inc
  exact dep.imp (expose N l M E b sig a loc visible) (expose N l M _ b sig a loc visible)

end
end QuarterTurns.Circuit.Layout.Forward
