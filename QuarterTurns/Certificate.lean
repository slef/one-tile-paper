import QuarterTurns.Combine

/-! A finite certificate for packing a list of simultaneous equations.
The input is one or more lists of lift points. We include all rotations.
The certificate uses only integers, products and lists, so it admits a
uniform check independent of the original quotient or the lift indices. -/
namespace QuarterTurns.Certificate
open Function Square Orbit
abbrev Deck := Shape × List Shape
abbrev Row := Cell × Shape
abbrev Code := ℕ × List Row

def turn (s : Shape) := s.map J

def rotations (s : Shape) : List Shape :=
  [s,turn s,turn (turn s),turn (turn (turn s))]

def bases (d : Deck) := d.1 :: d.2
def rows (d : Deck) := (bases d).flatMap rotations

def residue (i j : ℕ) : Cell := (↑i,↑j)
def delta (m i j : ℕ) : Cell := ((i : ℤ)-m,(j : ℤ)-m)

def Good (d : Deck) (c : Code) :=
  1 < c.1 ∧
  (∀ i ∈ List.range c.1, ∀ j ∈ List.range c.1,
    ∃ a ∈ c.2, Aligned c.1 (residue i j) a.1) ∧
  (∀ a ∈ c.2, ∀ b ∈ c.2, ¬Aligned c.1 a.1 b.1 ∨ a = b) ∧
  (∀ a ∈ c.2, (∃ l ∈ rows d, a.2 = l) ∧
    ∃ b ∈ c.2, b.1 = D a.1 ∧ b.2 = turn a.2) ∧
  (∀ l ∈ rows d, ∀ i ∈ List.range (2*c.1+1), ∀ j ∈ List.range (2*c.1+1),
    Aligned c.1 (delta c.1 i j) 0 ∨
    ∃ a ∈ c.2, ∃ b ∈ c.2, a.2 = l ∧ b.2 = l ∧ delta c.1 i j + a.1 = b.1)

abbrev Colour (d : Deck) := ↥(bases d).toFinset × Fin 4

instance (d : Deck) : Nonempty (Colour d) := ⟨⟨d.1,by simp [bases]⟩,0⟩

def next {d : Deck} (c : Colour d) : Colour d := (c.1,c.2+1)

theorem cycle (d : Deck) : Cycle (next (d := d)) := by
  rintro ⟨l,i⟩
  simp [next,Prod.ext_iff]; omega

def render {d : Deck} (c : Colour d) : Shape := c.1.val.map (spin J c.2)

theorem render_next {d : Deck} (c : Colour d) : render (next c) = turn (render c) := by
  simp only [render,next,turn,List.map_map]
  exact List.map_congr_left fun x _ => step Batch.cycleJ _ _

theorem mem_rotations (l s : Shape) :
    l ∈ rotations s ↔ ∃ k : Fin 4, s.map (spin J k) = l := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by change l.map id = l; simp⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,by simp only [turn,List.map_map]; rfl⟩
    · exact ⟨3,by simp only [turn,List.map_map]; rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact Or.inl (List.map_id _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (by simp only [turn,List.map_map]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (by simp only [turn,List.map_map]; rfl)))

theorem mem_rows (d : Deck) (l : Shape) : l ∈ rows d ↔ ∃ c : Colour d, render c = l := by
  rw [rows,List.mem_flatMap]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨k,hk⟩ := (mem_rotations _ _).mp h
    exact ⟨(⟨s,List.mem_toFinset.mpr hs⟩,k),hk⟩
  · rintro ⟨⟨s,k⟩,rfl⟩
    exact ⟨s.val,List.mem_toFinset.mp s.property,(mem_rotations _ _).mpr ⟨k,rfl⟩⟩

theorem exists_good (d : Deck) : ∃ c, Good d c := by
  classical
  let n := size (Colour d)
  have hn : 0 < n := size_pos _
  obtain ⟨f,h⟩ := exists_cover _ (cycle d)
  let tag := fun a : Grid n => label hn next f (point a)
  let W := fun a : Grid n => liftAt hn f (point a)
  let r := fun a : Grid n => (W a,render (tag a))
  let m := (side n).toNat
  have em : (m : ℤ) = side n := Int.toNat_of_nonneg (positive hn).le
  let L := Finset.univ.toList.map r
  have mem (a : Grid n) : r a ∈ L := by simp [L]
  have pull (a : Row) (ha : a ∈ L) : ∃ x, r x = a := by simpa [L] using ha
  refine ⟨(m,L),?_⟩
  unfold Good
  dsimp only
  rw [em]
  refine ⟨by unfold side at em; omega,?_,?_,?_,?_⟩
  · intro i _ j _
    let x := residue i j
    let a := index hn x
    refine ⟨r a,mem a,?_⟩
    exact (((congruent hn f (point a)).trans ((same hn).mp (reduce hn a))).symm)
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := pull a ha
    obtain ⟨y,rfl⟩ := pull b hb
    apply or_iff_not_imp_left.mpr
    rw [not_not]
    intro e
    have eq := (same hn).mpr (((congruent hn f (point x)).symm.trans e).trans
      (congruent hn f (point y)))
    rw [reduce,reduce] at eq
    rw [eq]
  · intro a ha
    obtain ⟨x,rfl⟩ := pull a ha
    refine ⟨⟨_,(mem_rows d _).mpr ⟨tag x,rfl⟩,rfl⟩,?_⟩
    let y := index hn (D (point x))
    have h₁ := representative hn next f (D (point x))
    have h₂ := rotate hn next f (cycle d) (point x)
    have e : tag y = next (tag x) := h₁.2.trans h₂.2
    exact ⟨r y,mem y,h₁.1.trans h₂.1,(congrArg render e).trans (render_next _)⟩
  · intro l hl i hi j hj
    obtain ⟨c,rfl⟩ := (mem_rows _ _).mp hl
    have near : Near (side n) (delta m i j) 0 := by
      simp only [List.mem_range] at hi hj
      simp [Near,delta]; omega
    by_cases e : Aligned (side n) (delta m i j) 0
    · exact Or.inl e
    obtain ⟨x,y,hx,hy,eq⟩ := h c _ _ near e
    exact Or.inr ⟨r x,mem x,r y,mem y,congrArg render hx,congrArg render hy,by
      simpa only [zero_add] using eq⟩

end QuarterTurns.Certificate
