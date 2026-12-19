import QuarterTurns.RunCompiler

/-! Elementary masks for certifying the forward direction. A stripe
uses disjoint triples of columns. Its centers are the intersection of
two congruence classes. Taking the second modulus to be one includes
ordinary intervals. -/
namespace QuarterTurns.Mask
open Read Lift Grid
open scoped Classical
attribute [local instance] Circuit.primeFact

abbrev Centers := ℕ × ℤ × ℕ × ℤ
def center (c : Centers) (x : ℤ) :=
  x ≡ c.2.1 [ZMOD c.1] ∧ x ≡ c.2.2.2 [ZMOD c.2.2.1]

def selected (c : Centers) (x : ℤ) :=
  center c (x+1) ∨ center c x ∨ center c (x-1)

theorem layout (c : Centers) (h : 3 ≤ c.1) :
    Triples.Layout (selected c) (center c) where
  cover x := (Triples.cover_iff x).symm
  unique := Triples.separated (h := (c.2.1 : ZMod c.1)) h
    (fun x hx => (ZMod.intCast_eq_intCast_iff x _ _).mpr hx.1)

def stripe (c : Centers) (z t : Cell) :=
  (selected c z.1 ↔ selected c t.1) ∧
  (selected c z.1 → z.2 = t.2) ∧ (¬ selected c z.1 → z.1 = t.1)

def flip (b : Bool) (x : Cell) := if b then x.swap else x

def row (N : ℕ) (s : Shape) (z t : Cell) := BarVertex.pair N s z = BarVertex.pair N s t

def common (d : Rectangles.Data) (z t : Cell) := Rectangles.word d z = Rectangles.word d t

/-- Kinds zero and one use the common vertex and one rectangle.
Kind two uses a single coordinate. Larger kinds use a stripe. -/
abbrev Code := ℕ × Shape × Bool × Centers

def valid (d : Rectangles.Data) (m : Code) :=
  if m.1 = 0 then True else if m.1 = 1 then m.2.1 ∈ d.2 else if m.1 = 2 then True
  else 3 ≤ m.2.2.2.1 ∧ 0 < m.2.2.2.2.2.1

def rel (d : Rectangles.Data) (m : Code) (z t : Cell) :=
  if m.1 = 0 then common d z t else if m.1 = 1 then row d.1 m.2.1 z t
  else let u := flip m.2.2.1 z
       let v := flip m.2.2.1 t
       if m.1 = 2 then u.1 = v.1 else stripe m.2.2.2 u v

def tiles (r : Cell → Cell → Prop) :=
  ∃ U, Function.Bijective (points 1 U) ∧ ∀ p ∈ U, ∀ j, r (barPoint 1 p j) p.2

theorem swap {r : Cell → Cell → Prop} (h : tiles r) (b : Bool) :
    tiles (fun z t => r (flip b z) (flip b t)) := by
  cases b
  · exact h
  obtain ⟨U,bij,ok⟩ := h
  have hh := Move.swap.respects (f := fun _ => ()) (g := fun _ => ())
    (B := U) ⟨bij,fun _ _ _ => rfl⟩ (fun _ _ _ => rfl)
  refine ⟨_,hh.1,fun p hp j => ?_⟩
  change r (Move.swap.cell (barPoint 1 (p.1,p.2) j)) (Move.swap.cell p.2)
  rw [Move.swap.act]
  exact ok (Move.swap.axis p.1,Move.swap.cell p.2) hp _

theorem stripe_tiles (c : Centers) (h : 3 ≤ c.1) : tiles (stripe c) := by
  let L := layout c h
  refine ⟨_,L.tile,?_⟩
  rintro ⟨b,x,y⟩ hp j
  cases b
  · rw [Triples.at_h]
    have hx : selected c x := by simpa [Triples.atIndex] using L.selected hp 1
    have hu := L.selected hp j
    exact ⟨iff_of_true hu hx,fun _ => rfl,fun no => (no hu).elim⟩
  · rw [Triples.at_v]
    have no : ¬ selected c x := (show ¬ selected c x ∧ y % 3 = 1 from hp).1
    exact ⟨Iff.rfl,fun yes => (no yes).elim,fun _ => rfl⟩

theorem realizable {N : ℕ} [NeZero N] {l : List Shape} (h : Circuit.Problem (N,l))
    {m : Code} (ok : valid (N,l) m) : tiles (rel (N,l) m) := by
  obtain ⟨pairs,all⟩ := (Circuit.characterize (D := fun _ => Fin 2)
    (sizes N 0 7 (NeZero.pos _))).mp h.2.2
  unfold valid at ok
  unfold rel
  split_ifs at ok ⊢
  · exact all
  · exact pairs ⟨m.2.1,ok⟩
  · apply swap (r := fun z t => z.1 = t.1)
    exact Coordinates.along id
  · exact swap (stripe_tiles _ ok.1) _

def Supports {Y : Type} (d : Rectangles.Data) (f : Cell → Y) :=
  ∃ m, valid d m ∧ ∀ z t, rel d m z t → f z = f t

theorem Supports.respects {N : ℕ} [NeZero N] {l : List Shape} {Y : Type} {f : Cell → Y}
    (s : Supports (N,l) f) (h : Circuit.Problem (N,l)) : ∃ U, Respects f U := by
  obtain ⟨_,ok,dep⟩ := s
  obtain ⟨U,bij,eq⟩ := realizable h ok
  exact ⟨U,bij,fun p hp j => dep _ _ (eq p hp j)⟩

theorem Supports.factor {d : Rectangles.Data} {Y Z : Type} {f : Cell → Y} {g : Cell → Z}
    (s : Supports d f) (h : ∀ z t, f z = f t → g z = g t) : Supports d g := by
  obtain ⟨m,ok,dep⟩ := s
  exact ⟨m,ok,fun z t e => h _ _ (dep z t e)⟩

variable (d : Rectangles.Data)

theorem first : Supports d (fun z => z.1) :=
  ⟨(2,[],false,0,0,0,0),by simp [valid],fun _ _ h => h⟩

theorem second : Supports d (fun z => z.2) :=
  ⟨(2,[],true,0,0,0,0),by simp [valid],fun _ _ h => h⟩

theorem all_bits : Supports d (Rectangles.word d) :=
  ⟨(0,[],false,0,0,0,0),by simp [valid],fun _ _ h => h⟩

theorem two_bits (t : Rows d.2) : Supports d (BarVertex.pair d.1 t.val) :=
  ⟨(1,t.val,false,0,0,0,0),by simpa [valid] using t.property,fun _ _ h => h⟩

noncomputable def mark (S : ℤ → Prop) (z : Cell) := (S z.1,if S z.1 then z.2 else 0)

theorem stripes (b : Bool) {S T : ℤ → Prop} (ht : Triples.Layout S T)
    (c : Centers) (hp : 3 ≤ c.1) (hn : 0 < c.2.2.1) (he : ∀ i, T i ↔ center c i) :
    Supports d (fun z => mark S (flip b z)) := by
  have E : S = selected c := funext fun x => propext (by
    rw [ht.cover,Triples.cover_iff]; simp only [selected,he])
  refine ⟨(3,[],b,c),by simp [valid,hp,hn],fun z t h => ?_⟩
  change stripe c (flip b z) (flip b t) at h
  subst S
  by_cases a : selected c (flip b z).1
  · simp [mark,a,h.1.mp a,h.2.1 a]
  · simp [mark,a,mt h.1.mpr a]

theorem run {p N : ℕ} [Fact p.Prime] [NeZero N] (hp : 3 ≤ p) (b : Bool)
    (t : ZMod p ⊕ ZMod N) :
    Supports d (fun z => mark (fun x =>
      Circuit.Layout.VertexTests.answer N (x : ZMod N) (x : ZMod p) (.inr t)) (flip b z)) := by
  cases t with
  | inl h =>
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective h
    apply stripes d b (Triples.interval hp h) (p,i,1,0) hp Nat.zero_lt_one
    intro x
    simp [center,← ZMod.intCast_eq_intCast_iff x i p,hi,Int.modEq_iff_dvd]
  | inr h =>
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective (h+1)
    apply stripes d b (Triples.marked_interval hp h) (p,1,N,i) hp (NeZero.pos _)
    intro x
    simp only [center,← ZMod.intCast_eq_intCast_iff x i N,
      ← ZMod.intCast_eq_intCast_iff x 1 p,Int.cast_one,hi]

end QuarterTurns.Mask
