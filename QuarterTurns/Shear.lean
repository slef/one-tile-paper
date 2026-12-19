import QuarterTurns.BasicTest

/-! Exact coverage of every position window by the proposed records.
The inner solution may depend on the first high index. The displacement
may depend on the entire chosen inner record. Applying the construction
twice handles both position factors, including cross-dependence on the
other first high index. -/
namespace QuarterTurns.Shear
open Function Position Layers Lift
variable {L : ℕ} [NeZero L]

theorem unique_window (u r : Coord L) :
    ∃! j : Digit L, ∃ v : Digit L, u - lift j = high v + r := by
  obtain ⟨⟨v,j⟩,e⟩ := Window.digits.2 (u-r)
  change high v + lift j = u-r at e
  have eq : u = high v + lift j + r := sub_eq_iff_eq_add.mp e.symm
  refine ⟨j,⟨v,by rw [eq]; abel⟩,?_⟩
  rintro k ⟨w,hk⟩
  have he : high w + lift k = u-r := by rw [sub_eq_iff_eq_add.mp hk]; abel
  exact (Prod.mk.inj (Window.digits.1 (a₁ := (w,k)) (a₂ := (v,j)) (he.trans e.symm))).2

theorem first (u : Coord L) : ∃ v : Digit L, ∃ j : Digit L,
    u - lift j = high v ∧
    ∀ w k, u - lift k = high w → w = v ∧ k = j := by
  obtain ⟨j,⟨v,he⟩,uniq⟩ := unique_window u 0
  rw [add_zero] at he
  refine ⟨v,j,he,fun w k h => ?_⟩
  have hj := uniq k ⟨w,by simpa using h⟩
  subst k
  exact ⟨high_injective (h.symm.trans he),rfl⟩

variable {G B : Type} [AddCommGroup G]
    (S : Digit L → Set G) (Z : Digit L → G → Digit L) (t : B → G)

def graph : Set (Sq (L*L) × G) :=
  {p | ∃ v w, p.2 ∈ S v ∧ p.1 = record v w (Z v p.2)}

def windows (t : B → G) (p : Sq L × B) : Sq (L*L) × G :=
  ((lift p.1.1,lift p.1.2),t p.2)

omit [NeZero L] in
theorem at_target (x : G) (u r : Coord L) (v j : Digit L)
    (one : u - lift j = high v)
    (uniq : ∀ w k, u - lift k = high w → w = v ∧ k = j)
    (a b : Digit L) (i : B) :
    ((u,r),x) - windows t ((a,b),i) ∈ graph S Z ↔
      a = j ∧ x - t i ∈ S v ∧
        ∃ w, r - lift b = high w + lift (Z v (x - t i) - v) := by
  constructor
  · rintro ⟨w,y,mem,eq⟩
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := uniq w a e
    exact ⟨rfl,mem,y,f⟩
  · rintro ⟨rfl,mem,w,eq⟩
    exact ⟨v,w,mem,Prod.ext one eq⟩

/-- All other coordinates are read after the first window has determined
v, and before the translated second window determines the dummy index. -/
theorem exact_iff : Exact (graph S Z) (windows (L := L) t) ↔ ∀ v, Exact (S v) t := by
  constructor
  · intro test v x
    let u := high v + lift (0 : Digit L)
    obtain ⟨v',j,one,uniq⟩ := first u
    obtain ⟨rfl,rfl⟩ := uniq v 0 (add_sub_cancel_right _ _)
    obtain ⟨⟨⟨a,b⟩,i⟩,hi,hu⟩ := test ((u,0),x)
    have h := (at_target S Z t x u 0 _ _ one uniq a b i).mp hi
    refine ⟨i,h.2.1,fun k hk => ?_⟩
    obtain ⟨b',hb',_⟩ := unique_window 0 (lift (Z v (x-t k)-v))
    exact (Prod.mk.inj (hu ((0,b'),k)
      ((at_target S Z t x u 0 _ _ one uniq _ _ _).mpr ⟨rfl,hk,hb'⟩))).2
  · rintro all ⟨⟨u,r⟩,x⟩
    obtain ⟨v,j,one,uniq⟩ := first u
    obtain ⟨i,hi,hu⟩ := all v x
    obtain ⟨b,hb,hb'⟩ := unique_window r (lift (Z v (x-t i)-v))
    refine ⟨((j,b),i),(at_target S Z t _ _ _ _ _ one uniq _ _ _).mpr ⟨rfl,hi,hb⟩,?_⟩
    rintro ⟨⟨a,b'⟩,i'⟩ he
    obtain ⟨rfl,hx,hw⟩ := (at_target S Z t _ _ _ _ _ one uniq a b' i').mp he
    obtain rfl := hu i' hx
    rw [hb' b' hw]

end QuarterTurns.Shear
