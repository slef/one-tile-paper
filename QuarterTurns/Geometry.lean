import QuarterTurns.Problem

namespace QuarterTurns
open LeanTrominoes.Computability

/-- Rotate around the centre of a unit square. -/
def D (x : Cell) : Cell := (1-x.2, x.1)

def Invariant (S : Shape) : Prop := ∀ x, D x ∈ S ↔ x ∈ S

/-- Three copies of the mask, with their centres on a horizontal line. -/
def triple (S : Shape) (d : ℤ) : Shape :=
  S.flatMap fun x => [x, x+(d,0), x-(d,0)]

theorem triple_primrec : Primrec (fun a : Shape × ℤ => triple a.1 a.2) := by
  have offset : Primrec (fun a : (Shape × ℤ) × Cell => (a.1.2, (0 : ℤ))) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
  exact Primrec.list_flatMap Primrec.fst
    (Primrec.list_cons.comp Primrec.snd
      (Primrec.list_cons.comp (cell_add_primrec.comp Primrec.snd offset)
        (Primrec.list_cons.comp (cell_sub_primrec.comp Primrec.snd offset) (Primrec.const []))))

theorem central {S : Shape} (h : Invariant S) (d : ℤ) (x : Cell) :
    (1-x.1,1-x.2) ∈ triple S d ↔ x ∈ triple S d := by
  have aux (z : Cell) (hz : z ∈ triple S d) : (1-z.1,1-z.2) ∈ triple S d := by
    obtain ⟨y,hy,hz⟩ := List.mem_flatMap.mp hz
    refine List.mem_flatMap.mpr ⟨D (D y), (h _).mpr ((h _).mpr hy), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp [D, Prod.ext_iff] <;> omega
  constructor
  · intro hx
    simpa using aux _ hx
  · exact aux x

def PairCovers (S : Shape) (d : ℤ) (p : Bool × Cell) (z : Cell) : Prop :=
  ∃ x ∈ S, z = p.2+x ∨ z = p.2+x+(if p.1 then (0,d) else (d,0)) ∨
    z = p.2+x-(if p.1 then (0,d) else (d,0))

def PairTiles (S : Shape) (d : ℤ) : Prop :=
  ∃ chosen : Set (Bool × Cell), ∀ z, ∃! p, p ∈ chosen ∧ PairCovers S d p z

def normalize (p : ℕ × Cell) : Bool × Cell :=
  match p.1 with
  | 0 => (false,p.2)
  | 1 => (true,p.2-(1,0))
  | 2 => (false,p.2-(1,1))
  | _ => (true,p.2-(0,1))

private theorem mem_turn {S : Shape} (h : Invariant S) (k : ℕ) (x : Cell) :
    turns k x - (normalize (k,0)).2 ∈ S ↔ x ∈ S := by
  match k with
  | 0 => simp [turns,normalize]
  | 1 =>
    have e : turns 1 x - (normalize (1,0)).2 = D x := by
      simp [turns,normalize,D,J,Prod.ext_iff]; omega
    rw [e,h]
  | 2 =>
    have e : turns 2 x - (normalize (2,0)).2 = D (D x) := by
      simp [turns,normalize,D,Prod.ext_iff]; omega
    rw [e,h,h]
  | k+3 =>
    have e : turns (k+3) x - (normalize (k+3,0)).2 = D (D (D x)) := by
      simp [turns,normalize,D,J,Prod.ext_iff]; omega
    rw [e,h,h,h]

private theorem preimage_turn (k : ℕ) (y : Cell) :
    ∃ x, turns k x - (normalize (k,0)).2 = y := by
  match k with
  | 0 => exact ⟨y, by simp [turns,normalize]⟩
  | 1 => exact ⟨(y.2,1-y.1), by simp [turns,normalize,J]⟩
  | 2 => exact ⟨(1-y.1,1-y.2), by simp [turns,normalize]⟩
  | k+3 => exact ⟨(1-y.2,y.1), by simp [turns,normalize,J]⟩

private theorem component (k : ℕ) (a x z : Cell) (d : ℤ) :
    (∃ y ∈ [x,x+(d,0),x-(d,0)], a + turns k y = z) ↔
    let p := normalize (k,a)
    let w := p.2 + (turns k x - (normalize (k,0)).2)
    let t : Cell := if p.1 then (0,d) else (d,0)
    z = w ∨ z = w+t ∨ z = w-t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right,
    exists_or, exists_eq_left]
  match k with
  | 0 | 1 | 2 | _+3 => simp [normalize,turns,J,Prod.ext_iff]; omega

theorem normalize_correct {S : Shape} (h : Invariant S) (d : ℤ) (p : ℕ × Cell)
    (legal : p.1 < 4) (z : Cell) :
    Covers (triple S d) p z ↔ PairCovers S d (normalize p) z := by
  rcases p with ⟨k,a⟩
  constructor
  · rintro ⟨_,y,hy,hz⟩
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
    exact ⟨_, (mem_turn h k x).mpr hx, (component k a x z d).mp ⟨y,hy,hz⟩⟩
  · rintro ⟨y,hy,hz⟩
    obtain ⟨x,rfl⟩ := preimage_turn k y
    obtain ⟨t,ht,he⟩ := (component k a x z d).mpr hz
    exact ⟨legal,t,List.mem_flatMap.mpr ⟨x,(mem_turn h k x).mp hy,ht⟩,he⟩

/-- Transfer an exact cover along a map that preserves each legal footprint.
The map need not be injective on the space of all placements. -/
theorem map_cover_on {A B Z : Type} {P : A → Z → Prop} {Q : B → Z → Prop}
    (f : A → B) (legal : A → Prop)
    (valid : ∀ a z, P a z → legal a)
    (same : ∀ a, legal a → ∀ z, P a z ↔ Q (f a) z)
    (t : Set A) (ht : ∀ z, ∃! a, a ∈ t ∧ P a z) :
    ∀ z, ∃! b, b ∈ f '' {a | a ∈ t ∧ legal a} ∧ Q b z := by
  intro z
  obtain ⟨a,⟨ha,hp⟩,hu⟩ := ht z
  have hl := valid a z hp
  refine ⟨f a,⟨⟨a,⟨ha,hl⟩,rfl⟩,(same a hl z).mp hp⟩,?_⟩
  rintro _ ⟨⟨b,⟨hb,hbl⟩,rfl⟩,hq⟩
  exact congrArg f (hu b ⟨hb,(same b hbl z).mpr hq⟩)

theorem map_cover {A B Z : Type} {P : A → Z → Prop} {Q : B → Z → Prop}
    (f : A → B) (legal : A → Prop)
    (valid : ∀ a z, P a z → legal a)
    (same : ∀ a, legal a → ∀ z, P a z ↔ Q (f a) z)
    (h : ∃ t : Set A, ∀ z, ∃! a, a ∈ t ∧ P a z) :
    ∃ t : Set B, ∀ z, ∃! b, b ∈ t ∧ Q b z := by
  obtain ⟨t,ht⟩ := h
  exact ⟨_,map_cover_on f legal valid same t ht⟩

/-- The last geometric step of Lemma 2 holds for arbitrary infinite tilings. -/
theorem triple_iff {S : Shape} (h : Invariant S) (d : ℤ) :
    Tiles (triple S d) ↔ PairTiles S d := by
  constructor
  · exact map_cover normalize (fun p => p.1 < 4) (fun _ _ hp => hp.1) (normalize_correct h d)
  · let f : Bool × Cell → ℕ × Cell := fun p =>
      if p.1 then (1,p.2+(1,0)) else (0,p.2)
    apply map_cover f (fun _ => True) (fun _ _ _ => trivial)
    intro p _ z
    have hl : (f p).1 < 4 := by cases p with | mk b a => cases b <;> simp [f]
    have he : normalize (f p) = p := by
      rcases p with ⟨b,a⟩
      cases b <;> simp [f,normalize]
    rw [normalize_correct h d _ hl, he]

end QuarterTurns
