import QuarterTurns.RunCompiler

/-! A simultaneous basic cover for arbitrary outputs depending on
the period, the two position indices, auxiliary lows and clock inputs.
The low residue on either dummy axis can depend on both active indices. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Channel Lift Bundle
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
attribute [local simp] Layout.high_zero
noncomputable section
open scoped Classical

section
variable {m : ℕ} [NeZero m]

def top (x : Coord m) : Digit m := (Window.digits.2 x).choose.1

theorem parts (x : Coord m) : high (top x) + lift (low m x) = x := by
  have eq := (Window.digits.2 x).choose_spec
  change high (top x) + lift (Window.digits.2 x).choose.2 = x at eq
  have e := congrArg (low m) eq
  simp at e
  rw [← e]
  exact eq

theorem top_eq {x : Coord m} {i j : Digit m} (e : high i + lift j = x) : top x = i :=
  congrArg Prod.fst (Window.digits.1 ((parts x).trans e.symm) :
    (top x,low m x) = (i,j))

@[simp] theorem top_high (i : Digit m) : top (high i) = i :=
  top_eq (j := 0) (by simp [lift])
@[simp] theorem top_lift (i : Digit m) : top (lift i) = 0 :=
  top_eq (j := i) (by simp)

theorem top_sub_high (x : Coord m) (i : Digit m) :
    top (x - high i) = top x - i := by
  apply top_eq (j := low m x)
  rw [sub_eq_add_neg,high_add,high_neg,add_right_comm,parts,sub_eq_add_neg]

theorem top_sub_low (x : Coord m) : top (x - lift (low m x)) = top x :=
  top_eq (j := 0) (by rw [eq_sub_iff_add_eq]; simpa [lift] using parts x)

theorem drop (x y : Coord m) (d : Digit m) (b : Sq m) :
    (low m (x-lift b.1),low m (y-lift b.2)-d) = (low m x,low m y-d) - b := by
  rw [map_sub,map_sub,low_lift,low_lift]
  exact Prod.ext rfl (sub_right_comm _ _ _)

end

variable (N : ℕ) (l : List Shape)
abbrev XY := Sq N × Digit (P N) × Digit (Q N)
abbrev Input := XY N × Low N l × D N l

/-- The β pair uses window order. Its first component is stored
over the second coordinate of the private or address square. -/
structure Pack where
  delta : Digit (P N) × Digit (Q N)
  beta : Low N l
  colour : D N l

abbrev Plan := Input N l → Pack N l

def pull (z : W N l) : Input N l :=
  ((z.1.1.1,top z.1.1.2.1.1,top z.1.1.2.2.1),
    (fun i => Prod.map (low _) (low _) (z.1.2 i)),z.2)

def levels (z : W N l) : Low N l :=
  fun i => (top (z.1.2 i).2,top (z.1.2 i).1)

variable (f : Plan N l)
def index (z : W N l) : B N l :=
  let v := f (pull N l z)
  (((),(low _ z.1.1.2.1.1,low _ z.1.1.2.1.2 - v.delta.1),
    (low _ z.1.1.2.2.1,low _ z.1.1.2.2.2 - v.delta.2)),levels N l z - v.beta)

def cover : Set (W N l × D N l) :=
  {p | index N l f p.1 = 0 ∧ p.2 = (f (pull N l p.1)).colour}

theorem levels_sub (z : W N l) (b : B N l) :
    levels N l (z - win N l b) = levels N l z - b.2 := by
  funext i
  simp [levels,win,top_sub_high,Prod.ext_iff]

theorem pull_sub (z : W N l) (b : B N l)
    (p : b.1.2.1.1 = low _ z.1.1.2.1.1) (q : b.1.2.2.1 = low _ z.1.1.2.2.1) :
    pull N l (z - win N l b) = pull N l z := by
  simp [pull,win,Core.window,Prod.map,p,q,top_sub_low]

theorem fixed (z : W N l) :
    pull N l (z - win N l (index N l f z)) = pull N l z :=
  pull_sub N l z _ rfl rfl

theorem zero_iff (z : W N l) (b : B N l) :
    index N l f (z - win N l b) = 0 ↔ b = index N l f z := by
  have eq (h : pull N l (z - win N l b) = pull N l z) :
      index N l f (z - win N l b) = index N l f z - b := by
    unfold index
    rw [h,levels_sub]
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext
      (drop _ _ _ b.1.2.1) (drop _ _ _ b.1.2.2))) (sub_right_comm _ _ _)
  constructor
  · intro zero
    have e := (Prod.mk.inj (Prod.mk.inj zero).1).2
    have p := congrArg Prod.fst (Prod.mk.inj e).1
    have q := congrArg Prod.fst (Prod.mk.inj e).2
    change low _ (z.1.1.2.1.1 - lift b.1.2.1.1) = 0 at p
    change low _ (z.1.1.2.2.1 - lift b.1.2.2.1) = 0 at q
    rw [map_sub,low_lift,sub_eq_zero] at p q
    rw [eq (pull_sub N l z b p.symm q.symm),sub_eq_zero] at zero
    exact zero.symm
  · rintro rfl
    rw [eq (fixed N l f z),sub_self]

theorem member (z : W N l) (b : B N l) (d : D N l) :
    (z - win N l b,d) ∈ cover N l f ↔ b = index N l f z ∧ d = (f (pull N l z)).colour := by
  change index N l f _ = 0 ∧ _ ↔ _
  rw [zero_iff]
  apply and_congr_right
  rintro rfl
  rw [fixed]

theorem basic : Exact (cover N l f) (offsets (win N l) 0) := by
  rintro ⟨z,d⟩
  refine ⟨(index N l f z,d - (f (pull N l z)).colour),?_,?_⟩
  · simp [offsets,member]
  · rintro ⟨b,e⟩ h
    simp [offsets,member] at h
    exact Prod.ext h.1 (by rw [← h.2,sub_sub_cancel])

theorem entry (z : W N l) : Bundle.entry (basic N l f) z =
    (index N l f z,(f (pull N l z)).colour) := by
  obtain ⟨a,b⟩ := (Channel.basic (basic N l f) z _ _).mp
    ((member N l f z _ _).mpr ⟨rfl,rfl⟩)
  exact Prod.ext a.symm b.symm

theorem origin (z : W N l) : pull N l (Bundle.origin (basic N l f) z) = pull N l z := by
  have e := congrArg Prod.fst (entry N l f z)
  change (Channel.record _ z).1 = index N l f z at e
  unfold Bundle.origin
  rw [e,fixed]

end
end QuarterTurns.Circuit.Layout.Forward
