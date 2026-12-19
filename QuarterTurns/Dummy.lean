import QuarterTurns.GuardSquare

/-! A guarded invariance at the high digit removes all dependence on
the phase of the dummy window, even across a wrap around the square. -/
namespace QuarterTurns.Guard
open Function Channel Lift Position
variable {G P B A D K : Type} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup A] [AddCommGroup D] {w : B → G} {E : Set (G × P)}
    {σ : G ≃+ G} {τ : P ≃+ P} {m : ℕ} [NeZero m]
    (inc : Coord m →+ G)

def Sliding (w : B → G) :=
  ∀ b t, ∃ i : Digit m, ∃ c, w b - inc t = inc (high i) + w c

/-- Each window index has a full set of possible low offsets. -/
theorem sliding (full : ∀ b, ∃ g j, w b = g + inc (lift j) ∧
    ∀ k, ∃ c, w c = g + inc (lift k)) : Sliding inc w := by
  intro b t
  obtain ⟨g,j,e,h⟩ := full b
  obtain ⟨⟨i,k⟩,eq⟩ := Window.digits.2 (lift j-t)
  obtain ⟨c,hc⟩ := h k
  refine ⟨i,c,?_⟩
  change high i + lift k = lift j - t at eq
  rw [e,hc,add_sub_assoc,← map_sub,← eq,map_add]
  abel

omit [NeZero m] in
theorem phase (slide : Sliding inc w) (base : Exact E (offsets w 0)) {Y : Type} (f : P → Y)
    (fixed : ∀ z i, f (output base (z - inc (high i))) = f (output base z)) (z : G) (t : Coord m) :
    f (output base (z + inc t)) = f (output base z) := by
  let b := (record base (z + inc t)).1
  obtain ⟨i,c,e⟩ := slide b t
  have hm := (basic base (z + inc t) b _).mpr ⟨rfl,rfl⟩
  rw [show z + inc t - w b = z - inc (high i) - w c by
    rw [sub_sub,← e]; abel] at hm
  exact (congrArg f ((basic base _ _ _).mp hm).2).trans (fixed z i)

def dummy (sq : ∀ x, σ (σ x) = -x) : Lines σ (Digit m) :=
  lines sq (fun k => inc (high k)) (by simp) (by simp [high])

variable (a : View τ A) (d : View τ D) (r : Lines σ K)
    (sq : ∀ x, σ (σ x) = -x) (base : Exact E (offsets w 0))

theorem dummy_iff (slide : Sliding inc w) :
    Fixed d (dummy inc sq) base false ↔
      ∀ z t, d.read (output base (z + inc t)) = d.read (output base z) := by
  refine ⟨fun h => phase inc slide base d.read h,?_⟩
  intro h z i
  change d.read (output base (z - inc (high i))) = _
  simpa only [map_neg,← sub_eq_add_neg] using h z (-high i)

variable [Fintype B] [Fintype P] [Fintype A] [Fintype D]
    (inj : Injective w) (stable : ShiftFamily.Stable w σ) (onto : Surjective (joint a d))
    (cross : Cross a d r (dummy inc sq) base)

include inj stable onto cross in
theorem recover_phase (slide : Sliding inc w) (sep : Separate a d r (dummy inc sq) base)
    (live : Lit a r base false)
    (pass : ShiftFamily.Pass w σ τ (shifts a d r (dummy inc sq)) E) :
    ∀ z t, d.read (output base (z + inc t)) = d.read (output base z) :=
  (dummy_iff inc d sq base slide).mp
    ((guarded a d r _ inj stable onto base cross sep).mp pass false live)

include inj stable onto cross in
theorem supply_dummy (quiet : Fixed a r base true)
    (highOnly : ∀ z i, d.read (output base (z - inc (high i))) = d.read (output base z)) :
    ShiftFamily.Pass w σ τ (shifts a d r (dummy inc sq)) E := by
  apply (local_iff a d r _ inj stable onto base cross).mpr
  rintro (_|_) z ⟨h,g⟩
  · exact (fixed_iff d (dummy inc sq) base false).mp highOnly ⟨z,g⟩
  · exact (fixed_iff a r base true).mp quiet ⟨z,h⟩

end QuarterTurns.Guard
