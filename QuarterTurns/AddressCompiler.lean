import QuarterTurns.AddressBook

/-! Compile all frame and address controls together. Every satisfying
cover can be decoded in one orientation with a nonzero affine coordinate
system on every address axis. -/
namespace QuarterTurns.Copies.Constraint
variable {V W D B : Type} {L : V → Type} [AddCommGroup W] [AddCommGroup D]
    {f : ∀ i, Ordinary.Data (Alphabet L W i)} {w : B → W} {s : W ≃+ W} {t : D ≃+ D}
    [∀ v, DecidableEq (L v)] {p q : Request L W D}

def both (a : Constraint f w s t p) (b : Constraint f w s t q) :
    Constraint f w s t (fun u d => p u d ∧ q u d) where
  I := a.I ⊕ b.I
  test := Sum.elim a.test b.test
  valid
    | .inl g => a.valid g
    | .inr g => b.valid g
  sound := by
    constructor
    · rintro S base u ⟨h,k⟩ (g|g)
      · exact a.sound.supply base u h g
      · exact b.sound.supply base u k g
    · intro M base u c read spec checks r
      exact ⟨a.sound.recover base u c read spec (fun i => checks (.inl i)) r,
        b.sound.recover base u c read spec (fun i => checks (.inr i)) r⟩

end QuarterTurns.Copies.Constraint

namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) {E : Type} (L : E → Type)

def Affine (a : W N l → Labels N l L) :=
  ∀ i, ∃ c t u : Letter N l (some i), c ≠ 0 ∧ ∀ w,
    T N l L (a w) i = c*x N l (some i) w + t ∧
    U N l L (a w) i = c*y N l (some i) w + u

variable [NeZero N]
def Live (a : W N l → Labels N l L) :=
  ∃ w, ¬ Guard.Constant (primary N l) (fun z => F N l L (a z)) false w

def needs (req : Conditions N l L) : Option (Task N l) → Conditions N l L
  | none => req
  | some g => task N l L g

def joint (req : Conditions N l L) : Conditions N l L :=
  fun a d => ∀ g, needs N l L req g a d

theorem affine_of_cover {M : Set (W N l × D N l)} (base : Exact M (offsets (win N l) 0))
    (a : W N l → Labels N l L) (req : Conditions N l L)
    (pass : ∀ g r, Exact M (fun z : ↥(checks N l g) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))
    (points : ∀ w, sums N l L (a w))
    (limits : ∀ g, (rules N l g).Condition base (fun z => a z (index N l g)) (value N l L g))
    (h : joint N l L req a (output base)) (live : Live N l L a) :
    Affine N l L a := by
  intro i
  obtain ⟨z,p,hp⟩ := Layout.change N l (some i) base (fun u => pass ⟨some i,u⟩)
    (fun z => U N l L (a z) i) (fun u => limits ⟨some i,u⟩)
  exact Layout.affine N l (some i) (a := fun z => F N l L (a z))
    (S := fun z => S N l L (a z) i) (by simp) (h (some (.inl ()))) live
    (h (some (.inr (.inr (.inl i))))) (h (some (.inr (.inl i))))
    (fun w => points w i) (h (some (.inr (.inr (.inr i)))))
    ⟨z-inc N l (some i) p,z,hp⟩

variable {H C : Type} (ok : Labels N l L → Prop)
    (extra : H → Finset (W N l × D N l))
    (rule : C → Rule (spin N l) (reply N l)) (v : C → Var N l E)
    (target : ∀ g, lab N l L (v g)) (req : Conditions N l L)

def Solution :=
  Constrained (win N l) (spin N l) (reply N l) (fun u => sums N l L u ∧ ok u)
    (Sum.elim (checks N l) extra) (Sum.elim (rules N l) rule)
    (Sum.elim (index N l) v) (required N l L v target) (pos N l) (fun _ _ => True)
    (fun a d => joint N l L req a d ∧ Live N l L a ∧ Affine N l L a)

theorem normalized :
    InFrame (win N l) (fun u => sums N l L u ∧ ok u)
      (Sum.elim (checks N l) extra) (Sum.elim (rules N l) rule)
      (Sum.elim (index N l) v) (required N l L v target) (pos N l)
      (line N l none).raised (inc N l none) (turns N l none) (.inl none) (joint N l L req) ↔
    Solution N l L ok extra rule v target req := by
  constructor
  · rintro ⟨M,base,a,tests,points,limits,⟨h,live⟩,bars⟩
    refine ⟨M,base,a,tests,points,limits,⟨h,live,?_⟩,bars⟩
    exact affine_of_cover N l L base _ req (fun g => tests (.inl g))
      (fun z => (points (origin base z)).1) (fun g => limits (.inl g)) h live
  · rintro ⟨M,base,a,tests,points,limits,⟨h,live,_⟩,bars⟩
    exact ⟨M,base,a,tests,points,limits,⟨h,live⟩,bars⟩

variable [Fintype E] [∀ j, Fintype (L j)]
def Implemented :=
  ∀ f : ∀ j, Ordinary.Data (Alphabet (lab N l L) (W N l) j),
    Nonempty (Constraint f (win N l) (spin N l) (reply N l) req)

theorem implemented (make : Implemented N l L req) : Implemented N l L (joint N l L req) := by
  intro f
  obtain ⟨u⟩ := make f
  let c : ∀ g, Constraint f (win N l) (spin N l) (reply N l) (needs N l L req g)
    | none => u
    | some g => build N l L f g
  let _ : Fintype (Task N l) :=
    @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance (instFintypeSum _ _))
  exact ⟨Constraint.all (req := needs N l L req) c⟩

theorem compile [Finite H] [Finite C] (make : Implemented N l L req)
    (valid : ∀ h, (extra h).Nonempty) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Solution N l L ok extra rule v target req) := by
  let _ : Nonempty (Var N l E) := ⟨.inl none⟩
  let both := fun u => sums N l L u ∧ ok u
  obtain ⟨shape,ne,sym,e⟩ := Layout.compile N l both
    (Sum.elim (checks N l) extra) (Sum.elim (rules N l) rule) (Sum.elim (index N l) v)
    (required N l L v target) (.inl none) (implemented N l L req make)
    (forced N l L both extra rule v target) (by
      rintro (⟨i,g⟩|h)
      · exact Layout.valid N l i g
      · exact valid h)
  exact ⟨shape,ne,sym,e.trans (normalized N l L ok extra rule v target req)⟩

end
end QuarterTurns.Circuit.Layout.Book
