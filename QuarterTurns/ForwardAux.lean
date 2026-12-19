import QuarterTurns.ForwardGuards

/-! Tables for both control seeds on each square and the comparison
seed on each address axis. The two control views have a common high
output, including when exactly one of the seeds is inactive. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book Address
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

section
variable (i : Names N l) (j : Bool)
abbrev ControlTone := AuxActivity.Tone (small N l i j) (large N l i j)
abbrev ControlKey := Digit (Layout.key N l i j)
abbrev ControlTable := Table (Letter N l i) (ZMod (small N l i j))
  (ZMod (large N l i j)) (ControlKey N l i j)

def clockAt (u : Input N l) : ControlTone N l i j :=
  (u.2.2 (firstPort N l i j),u.2.2 (secondPort N l i j))

def coordAt (u : Input N l) : Letter N l i :=
  if i.isSome then (u.2.1 (.inr i)).2 else (u.2.1 (.inr i)).1 + (u.2.1 (.inr i)).2

def controlTable (u : Input N l) : ∀ j, ControlTable N l i j
  | false =>
    let F := (data N l i).control
    let E := F.choices.separate
    Table.make (E.L (clockAt N l i true u).1) E.src E.dst F.P
  | true =>
    let F := (data N l i).control
    let E := F.choices.separate
    Table.make (E.R (clockAt N l i false u).1) E.src E.dst F.Q

def controlView (u : Input N l) :=
  (controlTable N l i u j).view (coordAt N l i u)
    (clockAt N l i j u) (u.2.2 (privatePort N l i j))

theorem common (u : Input N l) :
    (controlView N l i false u).1 = (controlView N l i true u).1 := by
  let E := (data N l i).control.choices.separate
  exact congrArg E.dst.symm (E.agree (clockAt N l i false u).1 (clockAt N l i true u).1
    (E.src (coordAt N l i u)))

theorem control_valid (u : Input N l) : (controlTable N l i u j).Valid := by
  cases j <;> exact Table.valid _ _ _ _

theorem control_active (u : Input N l) :
    Frame.Active ((controlTable N l i u j).tag (coordAt N l i u)) ↔
      allowed N l i j (coordAt N l i u) := by
  let F := (data N l i).control
  let E := F.choices.separate
  let x := E.src (coordAt N l i u)
  cases j
  · exact ((E.L (clockAt N l i true u).1).active F.P x).trans
      (iff_of_eq (congrArg (· = none) (E.independentL _ x)))
  · exact ((E.R (clockAt N l i false u).1).active F.Q x).trans
      (iff_of_eq (congrArg (· = none) (E.independentR _ x)))

end

section
variable (i : Book.Axis N l)
abbrev CompareTone := AuxActivity.Tone (Left N l i) (Right N l i)
abbrev CompareTable := Table (Book.Letters N l i) (ZMod (Left N l i))
  (ZMod (Right N l i)) (Digit (Book.Private N l i))

def compareClock (u : Input N l) : CompareTone N l i :=
  (u.2.2 (smallPort N l i),u.2.2 (bigPort N l i))

def compareTable (u : Input N l) : CompareTable N l i :=
  (net N l).paths.channel (D := Book.Letters N l) i (axisData i).slots (axisData i).blocks
    (traffic N l u.1) (addressOf N l u)

def compareView (u : Input N l) :=
  (compareTable N l i u).view (addressOf N l u i)
    (compareClock N l i u) (u.2.2 (digitPort N l i))

theorem compare_valid (u : Input N l) : (compareTable N l i u).Valid :=
  (net N l).paths.channel_valid (D := Book.Letters N l) i (axisData i).slots (axisData i).blocks
      (traffic N l u.1) (addressOf N l u)

theorem compare_active (u : Input N l) :
    Frame.Active ((compareTable N l i u).tag (addressOf N l u i)) →
      permits N l i (packet N l (addressOf N l u) u.1) :=
  fun h => permission_of_activation N l _ _ _
    (((net N l).paths.active (D := Book.Letters N l) i (axisData i).slots (axisData i).blocks
      (traffic N l u.1) (addressOf N l u)).mp h)

theorem compare_same {z t : XY N} {u : Low N l} {d : D N l}
    (h : SameAt N l (owner N l (addressOf N l (z,u,d))) z t) :
    compareView N l i (z,u,d) = compareView N l i (t,u,d) :=
  (net N l).paths.local_view (D := Book.Letters N l) i (axisData i).slots (axisData i).blocks
    (local_of_visible N l (visible_eq N l h)) (compareClock N l i (z,u,d)) (d (digitPort N l i))

end
end
end QuarterTurns.Circuit.Layout.Forward
