import QuarterTurns.ForwardLimits

/-! All clock locks and all non-batch conditions for the assembled
cover. The three remaining families concern the rotated batches. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Channel Lift
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]
abbrev graph := cover N l (assemble N l)
abbrev good := Pass N l (assemble N l)

theorem lock {X Y : Type} [AddCommGroup Y] (q : Guard.View (reply N l) Y)
    (clock : X → W N l) (onto : Surjective q.read)
    (turn : ∀ x, ∃ y, spin N l (clock x) = clock y)
    (fix : ∀ z x, q.read (colours N l (assemble N l) (z - clock x)) =
      q.read (colours N l (assemble N l) z)) (t : X) :
    good N l (ShiftFamily.test (win N l) (Gate.lock q.read clock) t) := by
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  exact (Gate.locked _ clock (basic N l (assemble N l)) inj rot onto
    (fun p => by rw [q.commute,q.turn.map_eq_zero_iff]) turn).mpr
    (by rw [readOutput]; exact fix) t

theorem position_lock (s j : Bool) (x : Tone N l s j) :
    good N l (Pos.tests N l ⟨(s,j),some x⟩) := by
  let c := Pos.seed N l s j
  apply lock N l c.colour c.clock c.onto c.clock_turn _ x
  intro z a
  change Pos.out N l s j ((assemble N l (pull N l (z - c.clock a))).colour) =
    Pos.out N l s j ((assemble N l (pull N l z)).colour)
  rw [displays N l s j,displays N l s j]
  have e : (z - c.clock a).1 = z.1 := by simp [c,Pos.seed,inject]
  unfold observed chosen indexAtSide key
  simp only [pull,e]
  rfl

theorem compare_lock (i : Book.Axis N l) (x : CompareTone N l i) :
    good N l (compareTests N l ⟨i,some x⟩) := by
  let c := comparator N l i
  apply lock N l c.colour c.clock c.colour_onto c.clock_turn _ x
  intro z a
  unfold colours
  change (comparator N l i).colour.read _ = (comparator N l i).colour.read _
  rw [read_comparison,read_comparison]
  have e : (z - c.clock a).1 = z.1 := by simp [c,comparator,seed,inject]
  have ne : digitPort N l i ≠ smallPort N l i := by simp [digitPort,smallPort]
  have nf : digitPort N l i ≠ bigPort N l i := by simp [digitPort,bigPort]
  have k : (z - c.clock a).2 (digitPort N l i) = z.2 (digitPort N l i) := by
    simp [c,comparator,seed,inject,pin,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne nf]
  change (compareTable N l i _).tag _ ((z - c.clock a).2 (digitPort N l i)) = _
  rw [k]
  simp only [compareView,Address.Table.view,compareTable,addressOf,pull,e]
  rfl

theorem control_lock (i : Names N l) (j : Bool) (x : ControlTone N l i j) :
    good N l (test N l i ⟨j,some x⟩) := by
  let c := control N l i j
  apply lock N l c.colour c.clock c.colour_onto c.clock_turn _ x
  intro z a
  unfold colours
  change (control N l i j).colour.read _ = (control N l i j).colour.read _
  rw [read_control,read_control]
  have e : (z - c.clock a).1 = z.1 := by simp [c,control,seed,inject]
  have ne : privatePort N l i j ≠ firstPort N l i j := by
    cases j <;> simp [privatePort,firstPort]
  have nf : privatePort N l i j ≠ secondPort N l i j := by
    cases j <;> simp [privatePort,secondPort]
  have k : (z - c.clock a).2 (privatePort N l i j) = z.2 (privatePort N l i j) := by
    simp [c,control,seed,inject,pin,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne nf]
  have other : (z - c.clock a).2 (firstPort N l i (!j)) = z.2 (firstPort N l i (!j)) := by
    have ns : firstPort N l i (!j) ≠ firstPort N l i j := by cases j <;> simp [firstPort]
    have nt : firstPort N l i (!j) ≠ secondPort N l i j := by
      cases j <;> simp [firstPort,secondPort]
    simp [c,control,seed,inject,pin,Pi.single_eq_of_ne ns,Pi.single_eq_of_ne nt]
  simp only [controlView,Address.Table.view,pull,k,e]
  cases j <;> simp only [controlTable,clockAt] at other ⊢ <;>
    erw [other] <;> rfl

structure Batches : Prop where
  ctrl : ∀ i j, good N l (test N l i ⟨j,none⟩)
  cmp : ∀ i, good N l (compareTests N l ⟨i,none⟩)
  pos : ∀ s j, good N l (Pos.tests N l ⟨(s,j),none⟩)

theorem prepare (b : Batches N l) : Prepared N l := by
  refine construct N l (body N l) (assemble N l) ⟨?_,?_,?_,controls N l,comparisons N l,
    fun _ => valid_card N l _,guards N l _ (displays N l)⟩
      (mask_entries N l _ (local_outputs N l))
  · rintro ⟨i,j,_|x⟩
    · exact b.ctrl i j
    · exact control_lock N l i j x
  · rintro ⟨i,_|x⟩
    · exact b.cmp i
    · exact compare_lock N l i x
  · rintro ⟨⟨s,j⟩,_|x⟩
    · exact b.pos s j
    · exact position_lock N l s j x

theorem complete_of_batches (b : Batches N l) (h : Problem (N,l)) : Full N l :=
  Prepared.full N l (prepare N l b) h

end
end QuarterTurns.Circuit.Layout.Forward
