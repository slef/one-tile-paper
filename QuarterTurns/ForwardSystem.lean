import QuarterTurns.ForwardBase
import QuarterTurns.MaskAttach

/-! Plug a table of ordinary symbols and background data into the
common cover. The frame and address functions have unit slope. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Guard Channel Lift Bundle Copies Book VertexTests Read
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
attribute [local simp] Layout.high_zero
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

abbrev Body := Addr N l → XY N → ∀ j, VertexTests.Labels N l j
def addressOf (u : Input N l) : Addr N l := fun i => (u.2.1 (.inr (some i))).1

variable (b : Body N l)
def card (u : Input N l) : VertexTests.Data N l
  | .inl none => (u.2.1 (.inr none)).1 + (u.2.1 (.inr none)).2
  | .inl (some i) => (u.2.1 (.inr (some i))).2
  | .inr (.inl i) => addressOf N l u i
  | .inr (.inr (.inl i)) => addressOf N l u i + (u.2.1 (.inr (some i))).2
  | .inr (.inr (.inr j)) => b (addressOf N l u) u.1 j

abbrev label (w : W N l) := card N l b (pull N l w)

def cell (z : Cell) : XY N := (reduce N z,z.1,z.2)

def fixedAt (a : A N l) (z : Cell) : Input N l := (cell N z,a.1.2,a.2)

theorem readAt (a : A N l) (z : Cell) : pull N l (pos N l a z) = fixedAt N l a z := by
  simp [pull,pos,Core.plane,cell,fixedAt,Prod.map_def]

theorem indexAt (f : Plan N l) (a : A N l) (z : Cell) :
    index N l f (pos N l a z) =
      (((),(0,-(f (fixedAt N l a z)).delta.1),(0,-(f (fixedAt N l a z)).delta.2)),
        -(f (fixedAt N l a z)).beta) := by
  unfold index
  rw [readAt]
  have zero : levels N l (pos N l a z) = 0 := by
    funext j
    simp [levels,pos,Prod.map,Prod.ext_iff]
  rw [zero]
  simp [pos,Core.plane]

theorem tasks [NeZero N] (d : W N l → D N l) (g : Task N l) :
    task N l (VertexTests.Labels N l) g (label N l b) d := by
  rcases g with _|i|i|i
  · intro w z e
    exact congrArg (fun p => p.1 + p.2) e
  · exact fun _ _ e => e
  · exact fun _ _ e => e
  · exact Layout.canonical N l (some i) (by simp)

theorem affine : Affine N l (VertexTests.Labels N l) (label N l b) := by
  intro i
  refine ⟨1,0,0,one_ne_zero,fun w => ?_⟩
  rw [one_mul,one_mul,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

variable (f : Plan N l)
def colours (w : W N l) := (f (pull N l w)).colour

theorem readOutput : output (basic N l f) = colours N l f :=
  funext fun w => congrArg Prod.snd (entry N l f w)

theorem readOrigin : (fun w => label N l b (Bundle.origin (basic N l f) w)) = label N l b :=
  funext fun w => congrArg (card N l b) (origin N l f w)

def Planes :=
  ∀ a : A N l, ∃ U, Respects
    (fun z => (f (fixedAt N l a z),card N l b (fixedAt N l a z))) U

theorem bars (h : Planes N l b f) (a : A N l) :
    ∃ U, True ∧ Respects (fun z =>
      (Bundle.entry (basic N l f) (pos N l a z),
       label N l b (Bundle.origin (basic N l f) (pos N l a z)))) U := by
  obtain ⟨U,hu⟩ := h a
  refine ⟨U,trivial,hu.factor ?_⟩
  intro z t e
  obtain ⟨p,q⟩ := Prod.mk.inj e
  simp only [entry,indexAt,label,origin,readAt,p,q]

def msg (w : W N l) := message N l (Values N) (label N l b w)

theorem supported : support N l (Values N) (label N l b) (colours N l f) := by
  intro w z e
  obtain ⟨c,h⟩ := Prod.mk.inj e
  change w.1.1 = z.1.1 at c
  have addr : addressOf N l (pull N l w) = addressOf N l (pull N l z) := h
  have point : (pull N l w).1 = (pull N l z).1 := by simp [pull,c]
  change b (addressOf N l (pull N l w)) (pull N l w).1 none =
    b (addressOf N l (pull N l z)) (pull N l z).1 none
  rw [addr,point]

variable [NeZero N]
def Pass (T : Finset (W N l × D N l)) :=
  ∀ r, Exact (cover N l f) (fun u : ↥T => Orbit.spin (Prod.map (spin N l) (reply N l)) r u.val)

def Controls := ∀ i j w, Frame.Active (fun k =>
    (control N l i j).colour.read (colours N l f (w - (control N l i j).key k))) →
    allowed N l i j (label N l b w (.inl i))

def Comparisons := ∀ i w, Frame.Active (fun k =>
    (comparator N l i).colour.read (colours N l f (w - (comparator N l i).key k))) →
    permits N l i (msg N l b w)

structure Valid : Prop where
  controlTests : ∀ g, Pass N l f (checks N l g)
  wireTests : ∀ g, Pass N l f (compareTests N l g)
  positionTests : ∀ g, Pass N l f (Pos.tests N l g)
  controls : Controls N l b f
  comparisons : Comparisons N l b f
  points : ∀ z, acceptance N l (Values N) (legal N l) (label N l b z)
  guards : additional N l (requirements N l) (label N l b) (colours N l f)

abbrev accept (u : VertexTests.Data N l) :=
  sums N l (VertexTests.Labels N l) u ∧ acceptance N l (Values N) (legal N l) u
abbrev tests := Sum.elim (checks N l) (Sum.elim (compareTests N l) (Pos.tests N l))
abbrev limits := Sum.elim (rules N l) (Sum.elim (Book.forbid N l)
    (fun u : Empty => (u.elim : Rule (spin N l) (reply N l))))
abbrev varAt : Limits N l ⊕ Denied N l ⊕ Empty → Var N l (Option Keys) :=
  Sum.elim (Book.index N l) (Sum.elim (indexOf N l) (fun u : Empty => u.elim))
abbrev deniedAt := required N l (VertexTests.Labels N l)
  (Sum.elim (indexOf N l) (fun u : Empty => u.elim))
  (expected N l (Values N) (fun u : Empty => u.elim) (fun u => u.elim))
abbrev demand := joint N l (VertexTests.Labels N l)
    (Book.together N l (Values N) (additional N l (requirements N l)))

def Prepared := Ready (win N l) (accept N l) (tests N l) (limits N l) (varAt N l) (deniedAt N l)
  (pos N l) (N,l) (fun a d => demand N l a d ∧ Live N l (VertexTests.Labels N l) a ∧
    Affine N l (VertexTests.Labels N l) a)

theorem construct (h : Valid N l b f)
    (planes : ∀ a, Mask.Supports (N,l) (fun z =>
      (Bundle.entry (basic N l f) (pos N l a z),
       label N l b (Bundle.origin (basic N l f) (pos N l a z))))) : Prepared N l := by
  refine ⟨cover N l f,basic N l f,label N l b,?_,?_,?_,?_,planes⟩
  · rintro (g|g|g)
    · exact h.controlTests g
    · exact h.wireTests g
    · exact h.positionTests g
  · exact fun w => ⟨fun _ => rfl,h.points w⟩
  · rintro (⟨i,j,v,no⟩|⟨i,m,no⟩|g)
    · intro w
      refine ⟨fun k => ?_,fun eq act => ?_⟩
      · change label N l b (Bundle.origin _ _) _ = label N l b (Bundle.origin _ _) _
        simp only [label,origin]
        cases i <;> simp [Book.index,rules,restriction,control,seed,AuxActivity.Seed.rule,inject,pull,card] <;> rfl
      · apply no
        have ok := h.controls i j w (by rw [← readOutput]; exact act)
        have eq' : label N l b w (.inl i) = v := by
          change label N l b (Bundle.origin (basic N l f) w) (.inl i) = v at eq
          simpa only [label,origin] using eq
        rwa [eq'] at ok
    · intro w
      refine ⟨fun k => ?_,fun eq act => ?_⟩
      · change label N l b (Bundle.origin _ _) _ = label N l b (Bundle.origin _ _) _
        simp only [label,origin]
        simp [indexOf,Book.field,card,pull,Book.forbid,compareRule,comparator,
          seed,AuxActivity.Seed.rule,inject]
        rfl
      · apply no
        have ok := h.comparisons i w (by rw [← readOutput]; exact act)
        have eq' : msg N l b w = m := by
          change msg N l b (Bundle.origin _ _) = m at eq
          simpa only [msg,message,label,origin] using eq
        rwa [eq'] at ok
    · exact g.elim
  · rw [readOrigin,readOutput]
    refine ⟨?_,live_frame N l,affine N l b⟩
    rintro (_|g)
    · exact ⟨supported N l b f,h.guards⟩
    · exact tasks N l b _ g

theorem Prepared.full (h : Prepared N l) (sol : Problem (N,l)) : Full N l := by
  obtain ⟨S,base,a,check,ok,rules,need,planes⟩ := h
  refine ⟨S,base,a,check,ok,rules,need,fun i => ?_⟩
  exact ((planes i).respects sol).imp (fun _ t => ⟨trivial,t⟩)

theorem Prepared.ready (h : Prepared N l) :
    Ready (win N l) (accept N l) (tests N l) (limits N l) (varAt N l) (deniedAt N l)
      (pos N l) (N,l) (demand N l) := by
  obtain ⟨S,base,a,check,ok,rules,need,planes⟩ := h
  exact ⟨S,base,a,check,ok,rules,need.1,planes⟩

end
end QuarterTurns.Circuit.Layout.Forward
