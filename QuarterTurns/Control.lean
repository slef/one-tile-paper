import QuarterTurns.Chosen

/-! Two line tests with disjoint permissions force a change of the
ordinary frame symbol. The private shifts can have different types. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle Layers

variable {W D B V A : Type} [AddCommGroup W] [AddCommGroup D]
    {w : B → W} {S : Set (W × D)} {s : W ≃+ W} {t : D ≃+ D}
    (R : Rule s t) (base : Exact S (offsets w 0)) (src : V → W)

def Fires :=
  ∃ x, Frame.Active (fun l => R.observe (output base (src x - R.dir l)))

/-- The extra coordinates in the batch inversion may be arbitrary. -/
theorem fires_of_test {F G : Type} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] [Fintype V] [Nonempty R.L]
    (clock : Clock.Multiplier F) (colour : R.Q → F × G)
    (small : Fintype.card V < Fintype.card G) (nd : ¬ Fintype.card F ∣ Fintype.card V)
    (other : F × G → V → R.L → V × R.L)
    (test : Bijective (fun p : (F × G) × V × R.L =>
      (colour (R.observe (output base (src p.2.1 - R.dir p.2.2))) + Clock.e clock p.1,
        other p.1 p.2.1 p.2.2))) : Fires R base src := by
  obtain ⟨x,k,l,ne⟩ := Clock.activity_of_bijective clock
    (fun x k => colour (R.observe (output base (src x - R.dir k)))) small nd other test
  exact ⟨x,k,l,fun eq => ne (congrArg colour eq)⟩

def Allows (a : W → A) (allowed : A → Prop) :=
  ∀ j, ¬ allowed j → R.Condition base a j

theorem permitted {a : W → A} {allowed : A → Prop}
    (h : Allows R base a allowed) (act : Fires R base src) : ∃ x, allowed (a (src x)) := by
  obtain ⟨x,e⟩ := act
  exact ⟨x,by_contra fun no => (h _ no (src x)).2 rfl e⟩

variable (R' : Rule s t) {a : W → A} {left right : A → Prop}

theorem distinct (disj : ∀ j, ¬(left j ∧ right j))
    (h : Allows R base a left) (h' : Allows R' base a right)
    (act : Fires R base src) (act' : Fires R' base src) : Frame.Active (a ∘ src) := by
  obtain ⟨x,hx⟩ := permitted _ _ _ h act
  obtain ⟨y,hy⟩ := permitted _ _ _ h' act'
  exact ⟨x,y,fun eq => disj _ ⟨hx,by rwa [show a (src x) = a (src y) from eq]⟩⟩

theorem frame_change {m : ℕ} (inc : Sq m →+ W) (x : W) (line : V → Sq m)
    (disj : ∀ j, ¬(left j ∧ right j))
    (h : Allows R base a left) (h' : Allows R' base a right)
    (act : Fires R base (fun y => x + inc (line y)))
    (act' : Fires R' base (fun y => x + inc (line y))) :
    ∃ z p, a (z-inc p) ≠ a z := by
  obtain ⟨u,v,ne⟩ := distinct _ _ _ _ disj h h' act act'
  refine ⟨x+inc (line v),line v-line u,?_⟩
  rw [map_sub,add_sub_assoc,sub_sub_cancel]
  exact ne

end QuarterTurns.Guard
