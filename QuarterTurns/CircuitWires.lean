import QuarterTurns.ComparisonTests

/-! A comparison rule uses only the address and the bits stored at
that address. A source may be active for a zero bit, a destination
for a one bit. Two directed paths force equality on every wire. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Channel Lift Bundle Copies Address Address.Network
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

abbrev Wire := Wires N (P N) (Q N) l
abbrev Vertex := Nodes N (P N) (Q N) l
abbrev PathNode := Node (Vertex N l) (Dir (Wire N l))
abbrev Message := Addr N l × (Dir (Wire N l) → Bool)
def net : Address.Network (Vertex N l) (Wire N l) := network

def permits (i : Axis N l) (m : Message N l) :=
  ∀ p : Edge (Dir (Wire N l)), (net N l).paths.axis p = i →
    (net N l).paths.On p m.1 →
    (net N l).paths.Allowed (Letters N l) (fun e _ => m.2 e = true) p
      (m.1 ((net N l).paths.axis p))

abbrev Denied := Σ i : Axis N l, {m : Message N l // ¬ permits N l i m}

variable {E : Type} (L : E → Type)
def extend : Option E → Type
  | none => Message N l
  | some e => L e

abbrev Record := Labels N l (extend N l L)
def field : Var N l (Option E) := .inr (.inr (.inr none))
def message (a : Record N l L) : Message N l := a (field N l)
def matchesAt (a : Record N l L) := (message N l L a).1 = address N l (extend N l L) a
def support : Conditions N l (extend N l L) :=
  fun a _ => Guard.Factors (keep N l) (fun w => message N l L (a w))

variable [NeZero N]
def forbid (g : Denied N l) := compareRule N l g.1
def indexOf (_ : Denied N l) : Var N l (Option E) := field N l
def denied (g : Denied N l) : lab N l (extend N l L) (indexOf N l g) := g.2.val

def code (n : PathNode N l) := (net N l).paths.code (Letters N l) n

variable {a : W N l → Record N l L} (aff : Affine N l (extend N l L) a)
def select (n : PathNode N l) := (planes N l (extend N l L) aff (code N l n)).choose

def bits (z : Cell) (e : Dir (Wire N l)) (n : PathNode N l) :=
  (message N l L (a (pos N l (select N l L aff n) z))).2 e = true

variable {M : Set (W N l × D N l)} (base : Exact M (offsets (win N l) 0))
    (pass : ∀ g r, Exact M (fun z : ↥(compareTests N l g) =>
      Orbit.spin (Prod.map (spin N l) (reply N l)) r z.val))
    (matchAt : ∀ w, matchesAt N l L (a w))
    (depends : support N l L a (output base))
    (restrictions : ∀ g, (forbid N l g).Condition base (fun w => message N l L (a w)) g.2.val)

omit [NeZero N] in
include depends in
theorem read_bit (z : Cell) (e : Dir (Wire N l)) (n : PathNode N l) (w : W N l)
    (core : w.1.1 = Core.plane N (P N) (Q N) z)
    (addr : address N l (extend N l L) (a w) = code N l n) :
    bits N l L aff z e n ↔ (message N l L (a w)).2 e = true := by
  have eq := (planes N l (extend N l L) aff (code N l n)).choose_spec z
  have h := depends w (pos N l (select N l L aff n) z)
    (keep_eq N l _ aff core (addr.trans eq.symm))
  dsimp only at h
  unfold bits
  rw [h]

omit [NeZero N] in
theorem complete {i : Axis N l} {x y : Addr N l} (line : Same i x y) (eq : x i = y i) : x = y := by
  funext j
  by_cases h : j = i
  · exact h.symm ▸ eq
  · exact line j h

include pass matchAt depends restrictions in
theorem allowed_edge (z : Cell) (p : Edge (Dir (Wire N l))) :
    ∃ u, (net N l).paths.Allowed (Letters N l) (bits N l L aff z) p u := by
  let G := (net N l).paths
  let i := G.axis p
  obtain ⟨w,core,line,ok⟩ := hit N l i base pass _ aff z (code N l (G.start p))
    (fun w => message N l L (a w)) (permits N l i)
    (fun m h => restrictions ⟨i,m,h⟩)
  have he := matchAt w
  unfold matchesAt at he
  have onLine : G.On p (message N l L (a w)).1 := by rw [he]; exact line
  refine ⟨(message N l L (a w)).1 i,?_⟩
  rcases ok p rfl onLine with ⟨eq,h⟩|⟨eq,h⟩
  · left
    have addr := he.symm.trans (complete N l onLine eq)
    exact ⟨eq,mt (read_bit N l L aff base depends z _ _ w core addr).mp h⟩
  · right
    have same : Same i (message N l L (a w)).1 (code N l (G.finish p)) :=
      fun j ne => (onLine j ne).trans ((G.other (D := Letters N l) p j ne).symm)
    have addr := he.symm.trans (complete N l same eq)
    exact ⟨eq,(read_bit N l L aff base depends z _ _ w core addr).mpr h⟩

include pass matchAt depends restrictions in
theorem transmit (z : Cell) (e : Dir (Wire N l)) :
    bits N l L aff z e (.vertex ((net N l).paths.src e)) →
    bits N l L aff z e (.vertex ((net N l).paths.dst e)) :=
  (net N l).paths.transmit (bits N l L aff z)
    (fun p u => (net N l).paths.Allowed (Letters N l) (bits N l L aff z) p u)
    (allowed_edge N l L aff base pass matchAt depends restrictions z) (fun _ _ h => h) e


def agrees (m : Message N l) :=
  ∀ j, m.1 = code N l (.vertex ((net N l).left j)) ∨
    m.1 = code N l (.vertex ((net N l).right j)) → m.2 (j,false) = m.2 (j,true)

def edgeBit (z : Cell) (j : Wire N l) (v : Vertex N l) :=
  bits N l L aff z (j,false) (.vertex v)

variable (coherent : ∀ w, agrees N l (message N l L (a w)))

include pass matchAt depends restrictions coherent in
theorem wire_equal (z : Cell) (j : Wire N l) :
    edgeBit N l L aff z j ((net N l).left j) ↔ edgeBit N l L aff z j ((net N l).right j) := by
  have one (v : Vertex N l) (h : v = (net N l).left j ∨ v = (net N l).right j) :
      bits N l L aff z (j,false) (.vertex v) ↔ bits N l L aff z (j,true) (.vertex v) := by
    let w := pos N l (select N l L aff (.vertex v)) z
    have eq : (message N l L (a w)).1 = code N l (.vertex v) :=
      (matchAt w).trans ((planes N l _ aff (code N l (.vertex v))).choose_spec z)
    have e := coherent w j (by rw [eq]; rcases h with rfl|rfl <;> simp)
    exact iff_of_eq (congrArg (· = true) e)
  have f := transmit N l L aff base pass matchAt depends restrictions z (j,false)
  have b := transmit N l L aff base pass matchAt depends restrictions z (j,true)
  exact ⟨f,fun h => (one _ (.inl rfl)).mpr (b ((one _ (.inr rfl)).mp h))⟩

end
end QuarterTurns.Circuit.Layout.Book
