import QuarterTurns.CircuitWires

/-! Compile the wire comparisons, keeping the remaining vertex and
position tests as parameters. Every solution reads the same bit at
both ends and has a respecting bar tiling at each vertex. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies Address Address.Network Read
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape) {E : Type} (L : E → Type) [NeZero N]

def Delivery (ok : Record N l L → Prop) (req : Conditions N l (extend N l L))
    (b : Cell → Wire N l → Prop) :=
  ∃ r : Vertex N l → Cell → Record N l L,
    (∀ v z, ok (r v z) ∧ (message N l L (r v z)).1 = code N l (.vertex v)) ∧
    (∀ v z j, (net N l).incident v j → ((message N l L (r v z)).2 (j,false) = true ↔ b z j)) ∧
    (∀ v, ∃ U, Respects (r v) U) ∧ (net N l).Planes b ∧
    ∃ (a : W N l → Record N l L) (d : W N l → D N l) (loc : Vertex N l → A N l),
      req a d ∧ Live N l (extend N l L) a ∧
      Guard.Factors (read N l none) (fun w => F N l (extend N l L) (a w)) ∧
      ∀ v z, r v z = a (pos N l (loc v) z)

def Delivered (ok : Record N l L → Prop) (req : Conditions N l (extend N l L)) :=
  ∃ b, Delivery N l L ok req b

variable {H C : Type} (ok : Record N l L → Prop)
    (extra : H → Finset (W N l × D N l))
    (rule : C → Rule (spin N l) (reply N l)) (v : C → Var N l (Option E))
    (target : ∀ g, lab N l (extend N l L) (v g)) (req : Conditions N l (extend N l L))

def expected : ∀ g : Denied N l ⊕ C, lab N l (extend N l L) (Sum.elim (indexOf N l) v g)
  | .inl g => denied N l L g
  | .inr g => target g

def acceptance (u : Record N l L) :=
  matchesAt N l L u ∧ agrees N l (message N l L u) ∧ ok u

def together : Conditions N l (extend N l L) :=
  fun a d => support N l L a d ∧ req a d

def Wired :=
  Solution N l (extend N l L) (acceptance N l L ok)
    (Sum.elim (compareTests N l) extra) (Sum.elim (forbid N l) rule)
    (Sum.elim (indexOf N l) v) (expected N l L v target) (together N l L req)

theorem deliver (h : Wired N l L ok extra rule v target req) : Delivered N l L ok req := by
  obtain ⟨M,base,a,tests,points,limits,⟨need,live,aff⟩,bars⟩ := h
  let label := fun w => a (origin base w)
  let r := fun v z => label (pos N l (select N l L aff (.vertex v)) z)
  let b := fun z j => edgeBit N l L aff z j ((net N l).left j)
  have deps : support N l L label (output base) := (show together N l L req label
    (output base) from need none).1
  have eq := wire_equal N l L aff base (fun g => tests (.inr (.inl g)))
    (fun w => (points (origin base w)).2.1) deps (fun g => limits (.inr (.inl g)))
    (fun w => (points (origin base w)).2.2.1)
  have visible (u z j) (inc : (net N l).incident u j) :
      (message N l L (r u z)).2 (j,false) = true ↔ b z j := by
    rcases inc with rfl|rfl
    · exact Iff.rfl
    · exact (eq z j).symm
  have tiles (u) : ∃ U, Respects (r u) U := by
    obtain ⟨U,_,hr⟩ := bars (select N l L aff (.vertex u))
    exact ⟨U,hr.factor (fun _ _ e => congrArg Prod.snd e)⟩
  have extraReq : together N l L req label (output base) := need none
  refine ⟨b,r,?_,visible,tiles,?_,label,output base,(fun v => select N l L aff (.vertex v)),
    extraReq.2,live,need (some (.inl ())),fun _ _ => rfl⟩
  · intro u z
    have hu := (points (origin base (pos N l (select N l L aff (.vertex u)) z))).2
    exact ⟨hu.2.2,hu.1.trans ((planes N l _ aff (code N l (.vertex u))).choose_spec z)⟩
  · intro u
    obtain ⟨U,hU⟩ := tiles u
    refine ⟨U,hU.factor (fun z z' e => ?_)⟩
    funext j
    apply propext
    exact and_congr_right (fun inc => (visible u z j inc).symm.trans
      ((by rw [e] : (message N l L (r u z)).2 (j,false) = true ↔
        (message N l L (r u z')).2 (j,false) = true).trans (visible u z' j inc)))

instance messageFinite : Fintype (Message N l) := instFintypeProd _ _
instance extraFinite [∀ j, Fintype (L j)] : ∀ j, Fintype (extend N l L j)
  | none => messageFinite N l
  | some j => inferInstanceAs (Fintype (L j))

variable [Fintype E] [∀ j, Fintype (L j)]

theorem implement (make : Implemented N l (extend N l L) req) :
    Implemented N l (extend N l L) (together N l L req) := by
  intro f
  obtain ⟨c⟩ := make f
  obtain ⟨inj,rot⟩ := (quotient N l).input_stable (off N l) (rotation N l) (stable N l)
  let d : Constraint f (win N l) (spin N l) (reply N l) (support N l L) :=
    Guard.supportConstraint f _ inj rot _ (keep_closed N l) (field N l)
  exact ⟨d.both c⟩

theorem compile_wires [Finite H] [Finite C] (make : Implemented N l (extend N l L) req)
    (valid : ∀ h, (extra h).Nonempty) :
    ∃ shape : Shape, shape ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ shape ↔ x ∈ shape) ∧
      (Tiles shape ↔ Wired N l L ok extra rule v target req) ∧
      (Tiles shape → Delivered N l L ok req) := by
  obtain ⟨shape,ne,sym,e⟩ := compile N l (extend N l L) (acceptance N l L ok)
    (Sum.elim (compareTests N l) extra) (Sum.elim (forbid N l) rule)
    (Sum.elim (indexOf N l) v) (expected N l L v target) (together N l L req)
    (implement N l L req make) (by
      rintro (g|g)
      · exact compare_valid N l g
      · exact valid g)
  exact ⟨shape,ne,sym,e,fun h => deliver N l L ok extra rule v target req (e.mp h)⟩

end
end QuarterTurns.Circuit.Layout.Book
