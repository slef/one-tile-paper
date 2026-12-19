import QuarterTurns.CircuitPosition
import QuarterTurns.CircuitFrame

/-! All four position channels on the same quotient. Each pair uses
a seven-prime block, including its position and private squares. -/
namespace QuarterTurns.Circuit.Layout.Pos
open Function Parameters Layers Position Channel Lift
attribute [local instance] Circuit.primeFact Layout.lowFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) (s j : Bool)

def left : Ports N l := .inl ⟨if s then (if j then 8 else 7) else (if j then 1 else 0),
  by cases s <;> cases j <;> decide⟩
def right : Ports N l := .inl ⟨if s then (if j then 11 else 10) else (if j then 4 else 3),
  by cases s <;> cases j <;> decide⟩
def priv : Private := ⟨if s then (if j then 13 else 12) else (if j then 6 else 5),
  by cases s <;> cases j <;> decide⟩

abbrev small := Mod N l (left N l s j)
abbrev big := Mod N l (right N l s j)
abbrev alphabet := width N l (priv s j)
abbrev Tone := AuxActivity.Tone (small N l s j) (big N l s j)

theorem sizes : period N s < big N l s j ∧ ¬ small N l s j ∣ period N s := by
  have ok (r u v : ℕ) (h : r < u) (g : u < v) :
      prime N u < prime N v ∧ ¬ prime N r ∣ prime N u :=
    ⟨increasing N g,(isPrime N _).coprime_iff_not_dvd.mp (Parameters.coprime _ h.ne)⟩
  cases s <;> cases j
  · exact ok 0 2 3 (by decide) (by decide)
  · exact ok 1 2 4 (by decide) (by decide)
  · exact ok 7 9 10 (by decide) (by decide)
  · exact ok 8 9 11 (by decide) (by decide)

def pair : PositionSeed.PairData (period N s) (alphabet N l s false) (alphabet N l s true)
    (small N l s false) (big N l s false) (small N l s true) (big N l s true) := by
  apply Classical.choice
  cases s
  · exact PositionSeed.supply_pair N (i := 0) (j := 1) (h := 2) (k := 3) (l := 4) (x := 5)
      (y := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact PositionSeed.supply_pair N (i := 7) (j := 8) (h := 9) (k := 10) (l := 11) (x := 12)
      (y := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem onto : Surjective (view N l (left N l s j) (right N l s j)).read := by
  have ne : left N l s j ≠ right N l s j := by cases s <;> cases j <;> simp [left,right]
  rintro ⟨a,b⟩
  refine ⟨pin N l (left N l s j) a + pin N l (right N l s j) b,?_⟩
  simp [view,port,pin,Pi.single_eq_of_ne ne,Pi.single_eq_of_ne ne.symm]

variable [NeZero N]
def seed : PositionActivity.Seed (spin N l) (reply N l)
    (small N l s j) (big N l s j) (alphabet N l s j) where
  left := match j with
    | false => (pair N l s).m
    | true => (pair N l s).u
  right := match j with
    | false => (pair N l s).n
    | true => (pair N l s).v
  clock u := inject N l (left N l s j) u.1 + inject N l (right N l s j) u.2
  key := key N l (priv s j)
  colour := view N l (left N l s j) (right N l s j)
  onto := onto N l s j
  clock_turn u := by
    refine ⟨((RotatedClock.unit (basis N l (left N l s j))).symm u.1,
      (RotatedClock.unit (basis N l (right N l s j))).symm u.2),?_⟩
    rw [map_add,inject_turn,inject_turn]

abbrev Index := Σ i : Bool × Bool, Option (Tone N l i.1 i.2)
abbrev tests (u : Index N l) :=
  (seed N l u.1.1 u.1.2).tests (slot N l u.1.1 (priv u.1.1 u.1.2))
    (line N l u.1.1) (dummy N l u.1.1) u.2

theorem valid (u : Index N l) : (tests N l u).Nonempty :=
  (seed N l u.1.1 u.1.2).valid _ _ _ _

abbrev out := (seed N l s j).colour.read

theorem activity {M : Set (W N l × D N l)} (base : Exact M (offsets (win N l) 0))
    (pass : ∀ g r, Exact M (fun z : ↥(tests N l g) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))
    (quiet : ∀ z i, out N l s j (output base (z - dummy N l s (high i))) =
      out N l s j (output base z)) (z : W N l) :
    ∃ v, Frame.Active (fun u : Digit (alphabet N l s j) =>
      out N l s j (output base (z - line N l s v - (seed N l s j).key (lift u)))) := by
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  have h : (seed N l s j).Pass (slot N l s (priv s j)) (line N l s) (dummy N l s) M :=
    fun t => pass ⟨(s,j),t⟩
  exact (seed N l s j).fires (slot N l s (priv s j)) (line N l s) (dummy N l s) base inj rot
    (sizes N l s j).1 (sizes N l s j).2 h quiet (sliding N l s) z

end
end QuarterTurns.Circuit.Layout.Pos
