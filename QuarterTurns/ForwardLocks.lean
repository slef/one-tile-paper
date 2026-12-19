import QuarterTurns.ForwardBody

/-! Satisfy the frame-guarded coordinate and permission dependencies
of the canonical records. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Guard Book VertexTests
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) [NeZero N]

theorem expand_turn (v : Base N) :
    spin N l (expand N l v) = expand N l ((core N).turn v) := by
  refine Prod.ext ?_ (map_zero (Background.input (Mod N l) (basis N l)))
  change (inputs N l).turn (v,0) = _
  rw [inputs,Layer.join_turn,Layer.turn_zero]
  rfl

theorem on_frame (b : Bool) (k) :
    keep N l ((primary N l).dir b k) = 0 := by
  refine Prod.ext (by cases b <;> rfl) (funext fun i => ?_)
  cases b <;> simp [primary,diagonal,keep,x,apart N l (some i) none (by simp)]

theorem locked_of {J Y : Type} [AddCommGroup J] (π : Base N →+ J) (g : W N l → Y)
    (h : ∀ w w', (keep N l w).2 = (keep N l w').2 → π w.1.1 = π w'.1.1 → g w = g w') :
    Locked N l π (sum N l none) g := by
  have dep : Factors (keep N l) g :=
    fun w w' e => h w w' (congrArg Prod.snd e) (congrArg π (Prod.mk.inj e).1)
  refine ⟨dep,Guard.Pair.realize _ _ (quiet_frame N l) ?_ ?_ ?_⟩
  · intro w k
    apply h
    · change (keep N l (w - expand N l k.val)).2 = _
      rw [map_sub,Prod.snd_sub]
      have zero : (keep N l (expand N l k.val)).2 = 0 := by
        funext i; simp [keep,x,read,expand]
      rw [zero,sub_zero]
    · change π (w.1.1 - k.val) = _
      rw [map_sub,show π k.val = 0 from k.property,sub_zero]
  · have eq (w : W N l) (v : Base N) :
        sum N l none (w - expand N l v) = sum N l none w := by
      simp [sum,x,y,read,expand]
    intro b w k
    cases b
    · exact eq w k.val
    · change sum N l none (w - spin N l (expand N l k.val)) = _
      rw [expand_turn,eq]
  · intro b w k
    apply dep
    rw [map_sub,on_frame,sub_zero]

theorem coordinates_locked (d : W N l → D N l) :
    locks N l (label N l (body N l)) d := by
  intro j
  apply locked_of N l (coord N j)
  intro w w' addr e
  change addressOf N l (pull N l w) = addressOf N l (pull N l w') at addr
  change coordinates N l (owner N l (addressOf N l (pull N l w))) (pull N l w).1 j =
    coordinates N l (owner N l (addressOf N l (pull N l w'))) (pull N l w').1 j
  rw [addr]
  rcases j with ⟨_|_,_|_⟩
  · change w.1.1.1.1 = w'.1.1.1.1 at e
    simp [coordinates,pull,e]
    rfl
  · change w.1.1.2.1.1 = w'.1.1.2.1.1 at e
    simp [coordinates,pull,e]
    rfl
  · change w.1.1.1.2 = w'.1.1.1.2 at e
    simp [coordinates,pull,e]
    rfl
  · change w.1.1.2.2.1 = w'.1.1.2.2.1 at e
    simp [coordinates,pull,e]
    rfl

omit [NeZero N] in
theorem flags_same (s : Bool) (v : Book.Vertex N l) (w w' : W N l)
    (e : retain N s w.1.1 = retain N s w'.1.1) :
    permitsAt N l s v (pull N l w).1 = permitsAt N l s v (pull N l w').1 := by
  cases s
  · have eq : w.1.1.1.2 = w'.1.1.1.2 := (Prod.mk.inj e).1
    have ep : w.1.1.2.1.1 = w'.1.1.2.1.1 := congrArg (fun z => z.2.1) e
    have eq' : w.1.1.2.2.1 = w'.1.1.2.2.1 := congrArg (fun z => z.2.2) e
    cases v with
    | horizontal t =>
        cases t <;> simp [permitsAt,planAt,chooseMode,pull,side,ep,eq']
    | vertical t =>
        cases t <;> simp [permitsAt,planAt,chooseMode,signal,pull,side,eq,ep,eq']
        rfl
    | _ => simp [permitsAt,planAt,chooseMode,pull,side,ep]
  · have eq : w.1.1.1.1 = w'.1.1.1.1 := (Prod.mk.inj e).1
    have ep : w.1.1.2.1.1 = w'.1.1.2.1.1 := congrArg (fun z => z.2.1) e
    have eq' : w.1.1.2.2.1 = w'.1.1.2.2.1 := congrArg (fun z => z.2.2) e
    cases v with
    | horizontal t =>
        cases t <;> simp [permitsAt,planAt,chooseMode,signal,pull,side,eq,ep,eq']
        rfl
    | vertical t =>
        cases t <;> simp [permitsAt,planAt,chooseMode,pull,side,ep,eq']
    | _ => simp [permitsAt,planAt,chooseMode,pull,side,eq']

theorem permissions_locked (d : W N l → D N l) (s : Bool) :
    flagLock N l s (label N l (body N l)) d := by
  apply locked_of N l (retain N s)
  intro w w' addr e
  change addressOf N l (pull N l w) = addressOf N l (pull N l w') at addr
  change permitsAt N l s (owner N l (addressOf N l (pull N l w))) (pull N l w).1 =
    permitsAt N l s (owner N l (addressOf N l (pull N l w'))) (pull N l w').1
  rw [addr,flags_same N l s _ _ _ e]

end
end QuarterTurns.Circuit.Layout.Forward
