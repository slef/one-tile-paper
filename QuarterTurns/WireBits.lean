import QuarterTurns.WireCompiler

/-! Characterization of the circuit problem by one bit per wire.
The vertex for each rectangle computes a conjunction. Its respecting
plane supplies the pair of bits and the common plane reads the products. -/
namespace QuarterTurns.Circuit.Layout.Book
open Parameters Grid Address.Network Read
attribute [local instance] Circuit.primeFact
variable (N : ℕ) (l : List Shape) (b : Cell → Wire N l → Prop)

def Products := ∀ z (t : Rows l), b z (.product t) ↔ b z (.col t) ∧ b z (.row t)

def Columns [NeZero N] :=
  ∃ (X : ZMod N → ZMod N) (P' : ZMod (P N) → ZMod (P N)),
    Check (Q N) (ask X P') ∧
    (∀ z t, b z (.horizontal t) ↔ ask X P' t z.1) ∧
    ∀ z t, b z (.col t) ↔ column t.val (X z.1)

def RowsRead [NeZero N] :=
  ∃ (Y : ZMod N → ZMod N) (Q' : ZMod (Q N) → ZMod (Q N)),
    Check (P N) (ask Y Q') ∧
    (∀ z t, b z (.vertical t) ↔ ask Y Q' t z.2) ∧
    ∀ z t, b z (.row t) ↔ row t.val (Y z.2)

variable [NeZero N]
def Signals := (net N l).Planes b ∧ Products N l b ∧ Columns N l b ∧ RowsRead N l b

omit [NeZero N] in
theorem extract (h : (net N l).Planes b) (v : Vertex N l) :
    ∃ U, Respects ((net N l).visible v b) U ∧
      ∀ z z', (net N l).visible v b z = (net N l).visible v b z' →
        ∀ j, (net N l).incident v j → b z j = b z' j := by
  obtain ⟨U,hU⟩ := h v
  refine ⟨U,hU,?_⟩
  intro z z' e j inc
  simpa only [visible,inc,true_and] using congrFun e j

theorem decode (h : Signals N l b) (big : 6 ≤ N) (div : 3 ∣ N) : Problem (N,l) := by
  obtain ⟨planes,products,⟨X,P',hx,hor,col⟩,⟨Y,Q',hy,ver,rw'⟩⟩ := h
  let a : Circuit.Labels N (P N) (Q N) l :=
    ⟨X,Y,P',Q',ask X P',ask Y Q',fun z t => (b z (.col t),b z (.row t)),
      fun z t => b z (.product t)⟩
  have sent : a.send = b := by
    funext z j
    cases j with
    | horizontal t => exact propext (hor z t).symm
    | vertical t => exact propext (ver z t).symm
    | col t => exact propext (col z t).symm
    | row t => exact propext (rw' z t).symm
    | product t => exact propext (products z t).symm
  have received : a.receive = b := by
    funext z j
    cases j with
    | horizontal t => exact propext (hor z t).symm
    | vertical t => exact propext (ver z t).symm
    | _ => rfl
  refine ⟨big,div,a,hx,hy,?_,?_,?_⟩
  · rw [sent,received]
    exact (net N l).route planes
  · intro t
    obtain ⟨U,hu,eq⟩ := extract N l b planes (.bar t)
    exact ⟨U,hu.factor (fun z z' e => Prod.ext
      (eq z z' e (.col t) (.inr rfl)) (eq z z' e (.row t) (.inr rfl)))⟩
  · obtain ⟨U,hu,eq⟩ := extract N l b planes .common
    exact ⟨U,hu.factor (fun z z' e => funext (fun t => eq z z' e (.product t) (.inr rfl)))⟩

theorem signals_iff (big : 6 ≤ N) (div : 3 ∣ N) :
    Problem (N,l) ↔ ∃ b, Signals N l b := by
  refine ⟨fun h => ?_,fun ⟨b,h⟩ => decode N l b h big div⟩
  have size := Grid.sizes N 0 7 (NeZero.pos _)
  obtain ⟨bars,common⟩ := (characterize size).mp h.2.2
  rw [← identity_label] at common
  refine ⟨(standard N (P N) (Q N) l).send, Circuit.planes _ _ bars common,
    fun _ _ => Iff.rfl,⟨id,id,Circuit.canonical size.hp size.rp size.rq,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,
    ⟨id,id,Circuit.canonical size.hq size.rq size.rp,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩

end QuarterTurns.Circuit.Layout.Book
