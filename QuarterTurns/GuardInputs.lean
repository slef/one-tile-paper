import QuarterTurns.Orient

/-! Disjoint frame and data inputs. The unconditional kernel tests
suffice for the independence assumptions of the directional gate. -/
namespace QuarterTurns.Guard
open Function Channel Lift
variable {G P B A D K L X Y : Type} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup A] [AddCommGroup D] [AddCommGroup X] [AddCommGroup Y]
    {w : B → G} {σ : G ≃+ G} {τ : P ≃+ P} {E : Set (G × P)}
    (a : View τ A) (d : View τ D) (r : Lines σ K) (u : Lines σ L)
    (left : G →+ X) (right : G →+ Y)

def Depends (base : Exact E (offsets w 0)) :=
  ∀ x y, left x = left y → a.read (output base x) = a.read (output base y)

theorem depends_iff [Fintype B] [Fintype P]
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : ShiftFamily.Stable w σ)
    (onto : Surjective a.read) (closed : ∀ g, left g = 0 → left (σ g) = 0) :
    ShiftFamily.Pass w σ τ (ShiftFamily.ignore a.read left) E ↔ Depends a left base :=
  ShiftFamily.reads a.read left base inj stable onto
    (fun p => by rw [a.commute,a.turn.map_eq_zero_iff]) closed

theorem independent (base : Exact E (offsets w 0))
    (onto : Surjective (left.prod right))
    (ha : Depends a left base) (hd : Depends d right base) :
    Separate a d r u base := by
  intro b x y
  obtain ⟨z,e⟩ := onto (left x,right y)
  obtain ⟨l,h⟩ := Prod.mk.inj e
  exact ⟨z,funext fun k => ha _ _ (by rw [map_sub,map_sub,l]),
    funext fun k => hd _ _ (by rw [map_sub,map_sub,h])⟩

theorem invisible (base : Exact E (offsets w 0)) (ha : Depends a left base)
    (b : Bool) (zero : ∀ k, left (r.dir b k) = 0) : Fixed a r base b :=
  fun _ k => ha _ _ (by rw [map_sub,zero,sub_zero])

theorem inputs (base : Exact E (offsets w 0))
    (ha : Depends a left base) (hd : Depends d right base)
    (l : ∀ b k, left (u.dir b k) = 0) (h : ∀ b k, right (r.dir b k) = 0) :
    Cross a d r u base :=
  fun b => ⟨invisible a u left base ha b (l b),invisible d r right base hd b (h b)⟩

/-- Only the chosen direction survives when the frame is constant
along the perpendicular line. -/
theorem directed [Fintype B] [Fintype P] [Fintype A] [Fintype D]
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : ShiftFamily.Stable w σ)
    (onto : Surjective (joint a d)) (split : Surjective (left.prod right))
    (ha : Depends a left base) (hd : Depends d right base)
    (l : ∀ b k, left (u.dir b k) = 0) (h : ∀ b k, right (r.dir b k) = 0)
    (live : Lit a r base false) (quiet : Fixed a r base true) :
    ShiftFamily.Pass w σ τ (shifts a d r u) E ↔ Fixed d u base false := by
  rw [guarded a d r u inj stable onto base (inputs a d r u left right base ha hd l h)
    (independent a d r u left right base split ha hd)]
  exact ⟨fun p => p false live,fun p b hb => by
    cases b
    · exact p
    · exact ((fixed_iff a r base true).mp quiet hb).elim⟩

end QuarterTurns.Guard
