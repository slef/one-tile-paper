import QuarterTurns.ForwardPosition

/-! The canonical position colours satisfy all three kinds of guard.
The inactive cases involve the full private coordinate, even when
the shift produces a carry into its high digit. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Guard Book VertexTests PositionSeed
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

theorem no_selector (u : Input N l) (s : Bool)
    (ban : VertexTests.forbid N l s (packet N l (addressOf N l u) u.1)) :
    available N l s (chosen N l s u) (indexAtSide N l s u) false ≠ true := by
  obtain ⟨h,addr,no⟩ := ban
  change addressOf N l u = code N l (.vertex ((net N l).right (selector N l s h))) at addr
  have eq : owner N l (addressOf N l u) = (net N l).right (selector N l s h) := by
    rw [addr,owner_code]
    rfl
  have absent := mt (received N l (addressOf N l u) u.1 (selector N l s h)
    (by rw [eq]; exact .inr rfl)).mpr no
  intro yes
  have live : (chosen N l s u).firstLive (indexAtSide N l s u) := of_decide_eq_true yes
  unfold chosen planAt at live
  rw [eq] at live
  have e : ((Pos.pair N l s).choices.select h).firstLive (indexAtSide N l s u) := by
    cases s <;> exact live
  have hit := ((Pos.pair N l s).choices.selected h _).1.mp e
  apply absent
  cases s <;> exact hit

variable [NeZero N]
theorem key_off (s j b : Bool) (k) :
    ∃ p, (keyLine N l s j).dir b k = place N l (.inl (Pos.priv s j)) p := by
  cases b
  · exact ⟨(k,0),rfl⟩
  · exact ⟨_,place_turn N l _ (k,0)⟩

theorem private_keep (s j b : Bool) (k) :
    keep N l ((keyLine N l s j).dir b k) = 0 := by
  obtain ⟨p,hp⟩ := key_off N l s j b k
  rw [hp]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [keep,x,read,place]

theorem private_frame (s j b : Bool) (w : W N l) :
    Constant (keyLine N l s j) (sum N l none) b w := by
  intro k
  obtain ⟨p,hp⟩ := key_off N l s j b k
  rw [hp]
  simp [sum,x,y,read,place]

abbrev recordAt := label N l (body N l)

theorem frame_fixed (s j b : Bool) (w : W N l) :
    Constant (primary N l) (observed N l s j ∘ pull N l) b w := by
  intro k
  have e : keep N l (w - (primary N l).dir b k) = keep N l w := by
    rw [map_sub,on_frame,sub_zero]
  have same {z z' : W N l} (eq : keep N l z = keep N l z') :
      chosen N l s (pull N l z) = chosen N l s (pull N l z') ∧
      indexAtSide N l s (pull N l z) = indexAtSide N l s (pull N l z') := by
    have a : addressOf N l (pull N l z) = addressOf N l (pull N l z') := (Prod.mk.inj eq).2
    have c : z.1.1 = z'.1.1 := (Prod.mk.inj eq).1
    unfold chosen indexAtSide
    rw [a]
    simp [pull,c]
  have ek : key N l s j (pull N l (w - (primary N l).dir b k)) =
      key N l s j (pull N l w) := by
    cases b <;> simp [key,pull,primary,diagonal,inc,place]
  simp only [Function.comp_apply,observed,(same e).1,(same e).2,ek]

theorem disabled (s j : Bool) (w : W N l)
    (no : flags N l (recordAt N l w) s j ≠ true) :
    Constant (keyLine N l s j) (observed N l s j ∘ pull N l) false w := by
  intro k
  let z := w - (keyLine N l s j).dir false k
  have e : keep N l z = keep N l w := by
    unfold z
    rw [map_sub,private_keep,sub_zero]
  have a : addressOf N l (pull N l z) = addressOf N l (pull N l w) := (Prod.mk.inj e).2
  have c : (pull N l z).1 = (pull N l w).1 := by
    have ec : z.1.1 = w.1.1 := (Prod.mk.inj e).1
    simp [pull,ec]
  have ch : chosen N l s (pull N l z) = chosen N l s (pull N l w) := by
    unfold chosen
    rw [a,c]
  have idx : indexAtSide N l s (pull N l z) = indexAtSide N l s (pull N l w) :=
    congrArg (side N s) c
  change observed N l s j (pull N l z) = _
  rw [observed,ch,idx]
  apply inactive N l s j _ _ no
  change (key N l s j (pull N l (w - place N l (.inl (Pos.priv s j)) (k,0)))).2 = _
  simp [key,pull,place]

variable (f : Plan N l)
def Displays := ∀ (s j : Bool) (u : Input N l),
  Pos.out N l s j (f u).colour = observed N l s j u

variable (showing : Displays N l f)
include showing

theorem private_policy {Z : Type} (s j : Bool) (a : W N l → Z) (tag : Z)
    (dep : Factors (keep N l) a)
    (off : ∀ w, a w = tag → flags N l (recordAt N l w) s j ≠ true) :
    policy (primary N l) (keyLine N l s j) (sum N l none) a tag
      (Pos.out N l s j ∘ colours N l f) := by
  have eq : Pos.out N l s j ∘ colours N l f = observed N l s j ∘ pull N l :=
    funext fun _ => showing s j _
  rw [eq]
  refine policy.realize _ _ (quiet_frame N l) (fun w h => disabled N l s j w (off w h))
    (private_frame N l s j) ?_ ?_ (frame_fixed N l s j)
  · intro b w k
    apply dep
    rw [map_sub,on_frame,sub_zero]
  · intro b w k
    apply dep
    rw [map_sub,private_keep,sub_zero]

theorem dummy_policy : quiet N l (recordAt N l) (colours N l f) := by
  rintro ⟨⟨s,j⟩,tag⟩
  let i := some (pick N l)
  let u := Guard.dummy (Pos.dummy N l s) (twice N l)
  change policy (primary N l) u (sum N l none) (y N l i) tag
    (Pos.out N l s j ∘ colours N l f)
  have eq : Pos.out N l s j ∘ colours N l f = observed N l s j ∘ pull N l :=
    funext fun _ => showing s j _
  rw [eq]
  have axis (b : Bool) (k) : ∃ v, u.dir b k = expand N l v := by
    cases b <;> cases s
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,expand_turn N l _⟩
    · exact ⟨_,expand_turn N l _⟩
  refine policy.realize _ _ (quiet_frame N l) ?_ ?_ ?_ ?_ (frame_fixed N l s j)
  · intro w _ k
    have e : pull N l (w - Pos.dummy N l s (high k)) = pull N l w := by
      cases s <;> simp [Pos.dummy,Core.firstDummy,Core.secondDummy,expand,pull]
    exact congrArg (observed N l s j) e
  · intro b w k
    obtain ⟨v,hv⟩ := axis b k
    rw [hv]
    simp [sum,x,y,read,expand]
  · intro b w k
    cases b <;> simp [primary,diagonal,y,apart N l i none (by simp [i])]
  · intro b w k
    obtain ⟨v,hv⟩ := axis b k
    rw [hv]
    simp [y,read,expand]

theorem guards : additional N l (requirements N l) (recordAt N l) (colours N l f) := by
  refine ⟨coordinates_locked N l _,⟨dummy_policy N l f showing,?_⟩,
    permissions_locked N l _,?_⟩
  · rintro ⟨s,m,h⟩
    apply private_policy N l f showing s false (msg N l (body N l)) m
      (supported N l (body N l) f)
    intro w e
    subst m
    exact no_selector N l (pull N l w) s h
  · rintro ⟨s,j,t,ht⟩
    apply private_policy N l f showing s j (fun w => flags N l (recordAt N l w) s) t
      (permissions_locked N l (colours N l f) s).1
    intro w e
    rw [e]
    exact ht

end
end QuarterTurns.Circuit.Layout.Forward
