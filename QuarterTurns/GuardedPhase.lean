import QuarterTurns.GuardSupport

/-! Dummy-phase removal on the projected solution of the ordinary
compiler. The observed value can be either a symbol of the source
record or a function of its background outputs. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle Position
variable {W D B K X Y A C Z : Type} [AddCommGroup W] [AddCommGroup D]
    [AddCommGroup X] [AddCommGroup Y] {w : B → W} {S : Set (W × D)}
    {s : W ≃+ W} {m : ℕ} [NeZero m] (inc : Coord m →+ W)
    (base : Exact S (offsets w 0))

omit [NeZero m] in
theorem phase_origin (slide : Sliding inc w) (g : W → Z)
    (h : ∀ x i, g (origin base (x - inc (high i))) = g (origin base x))
    (x : W) (t : Coord m) : g (origin base (x + inc t)) = g (origin base x) := by
  let b := (record base (x + inc t)).1
  obtain ⟨i,c,e⟩ := slide b t
  have move : x + inc t - w b = x - inc (high i) - w c := by rw [sub_sub,← e]; abel
  have hm := (Channel.basic base (x + inc t) b _).mpr ⟨rfl,rfl⟩
  rw [move] at hm
  have eq := ((Channel.basic base _ _ _).mp hm).1
  rw [← h x i]
  unfold origin
  exact congrArg g (move.trans (by rw [eq]))

variable (r : Lines s K) (sq : ∀ x, s (s x) = -x)
    {left : W →+ X} {right : W →+ Y} {a : W → A}
    (live : ∃ x, ¬Constant r a false x) (split : Surjective (left.prod right))
    (ha : Factors left a) (slide : Sliding inc w)

include live split ha slide in
theorem label_phase (g : W → Z) (hg : Factors right (g ∘ origin base))
    (pair : Pair r (dummy inc sq) a (g ∘ origin base)) (x : W) (t : Coord m) :
    g (origin base (x + inc t)) = g (origin base x) :=
  phase_origin inc base slide g (Pair.forces _ _ pair live split ha hg) x t

include live split ha slide in
theorem seed_phase (f : D → Z) (hf : Factors right (f ∘ output base))
    (d : W → C) (hd : Factors right d)
    (tests : ∀ j, policy r (dummy inc sq) a d j (f ∘ output base)) (x : W) (t : Coord m) :
    f (output base (x + inc t)) = f (output base x) :=
  phase inc slide base f (fun y => policy.forces _ _ (tests (d y)) live split ha hd hf y rfl) x t

end QuarterTurns.Guard
