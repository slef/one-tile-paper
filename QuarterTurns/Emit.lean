import QuarterTurns.Search

/-! Any accepted certificate yields the same simultaneous equations.
The order of the rows and all choices of representatives are immaterial. -/
namespace QuarterTurns.Certificate
open Square Function Reduction Spread LeanTrominoes.Computability

abbrev Site (c : Code) := ↥c.2.toFinset

def emit (c : Code) : Shape :=
  c.2.flatMap fun a => a.2.map fun x => a.1 + (c.1 : ℤ) • x

theorem emit_pr : Primrec emit := by
  apply Primrec.list_flatMap Primrec.snd
  unfold Primrec₂
  apply Primrec.list_map (PR.snd Primrec.snd)
  exact PR.add.comp (PR.fst (PR.snd Primrec.fst))
    (cell_scale_primrec.comp (PR.cast (PR.fst (PR.fst Primrec.fst))) Primrec.snd)

def tab (d : ℤ) (l : Shape) := table d (fun x : ↥l.toFinset => x.val)

theorem tab_bars (d : ℤ) (l : Shape) : HasBars (tab d l) l d := by
  intro k v
  rw [tab,bars]
  simp [PairCovers,mem_shape]

theorem tab_eq {T : Type} [Fintype T] {l : Shape} {r : T → Cell}
    (mem : ∀ x, x ∈ l ↔ ∃ i, r i = x) (d : ℤ) : tab d l = table d r := by
  ext ⟨k,v⟩
  rw [tab_bars,bars]
  simp only [PairCovers,mem,mem_shape]

def Nonvoid (Dk : Deck) := ∀ l ∈ rows Dk, ∃ x, x ∈ l

def Simultaneous (Dk : Deck) (d : ℤ) :=
  ∃ X : Config, ∀ l ∈ rows Dk, ∀ z, count (tab d l) 1 X z = 1

variable {Dk : Deck} {c : Code} (h : Good Dk c)

theorem site_mem (a : Site c) : a.val ∈ c.2 := List.mem_toFinset.mp a.property

namespace Good
include h

theorem pos : 0 < (c.1 : ℤ) := by have := h.1; omega

theorem unique (a b : Site c) (e : Aligned c.1 a.val.1 b.val.1) : a = b :=
  Subtype.ext ((h.2.2.1 a.val (site_mem a) b.val (site_mem b)).resolve_left (not_not.mpr e))

theorem member (a : Site c) : a.val.2 ∈ rows Dk := by
  obtain ⟨l,hl,e⟩ := (h.2.2.2.1 a.val (site_mem a)).1
  exact e.symm ▸ hl

theorem diff (l : Shape) (hl : l ∈ rows Dk) (x y : Cell)
    (near : Near c.1 x y) (bad : ¬Aligned c.1 x y) :
    ∃ a b : Site c, a.val.2 = l ∧ b.val.2 = l ∧ x + a.val.1 = y + b.val.1 := by
  let i := (x.1-y.1+c.1).toNat
  let j := (x.2-y.2+c.1).toNat
  unfold Near at near
  have eq : delta c.1 i j = x-y := by simp [delta,i,j,Prod.ext_iff]; omega
  have test := h.2.2.2.2 l hl i (List.mem_range.mpr (by unfold i; omega))
    j (List.mem_range.mpr (by unfold j; omega))
  rw [eq] at test
  rcases test with ⟨u,hu⟩|⟨a,ha,b,hb,e,f,g⟩
  · rw [zero_add] at hu
    exact False.elim (bad ⟨u,(sub_eq_iff_eq_add.mp hu).trans (add_comm _ _)⟩)
  · refine ⟨⟨a,List.mem_toFinset.mpr ha⟩,⟨b,List.mem_toFinset.mpr hb⟩,e,f,?_⟩
    change x + a.1 = y + b.1
    rw [← g]; abel

theorem occurs (l : Shape) (hl : l ∈ rows Dk) : ∃ a : Site c, a.val.2 = l := by
  have big := h.1
  have bad : ¬Aligned c.1 (1,0) 0 := by
    intro e
    have := Mask.small_eq e (by simp [Near]; omega)
    simp at this
  obtain ⟨a,_,ha,_⟩ := h.diff l hl (1,0) 0 (by simp [Near]; omega) bad
  exact ⟨a,ha⟩

theorem fundamental :
    Bijective (fun p : Site c × Cell => p.1.val.1 + (c.1 : ℤ) • p.2) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    change a.val.1 + (c.1 : ℤ) • x = b.val.1 + (c.1 : ℤ) • y at he
    have ab : a = b := h.unique a b ⟨y-x,by
      rw [smul_sub,← add_sub_assoc,← he,add_sub_cancel_right]⟩
    subst b
    have e := add_left_cancel he
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e
    exact Prod.ext rfl (Prod.ext (mul_left_cancel₀ h.pos.ne' e.1) (mul_left_cancel₀ h.pos.ne' e.2))
  · intro x
    let m : ℤ := c.1
    let i := (x.1 % m).toNat
    let j := (x.2 % m).toNat
    have hx := Int.emod_lt_of_pos x.1 h.pos
    have hy := Int.emod_lt_of_pos x.2 h.pos
    have := h.pos
    obtain ⟨a,ha,e⟩ := h.2.1 i (List.mem_range.mpr (by unfold i m; omega))
      j (List.mem_range.mpr (by unfold j m; omega))
    have rem : Aligned m x (residue i j) := by
      refine ⟨(x.1/m,x.2/m),?_⟩
      ext <;> simp [residue,i,j,Int.toNat_of_nonneg (Int.emod_nonneg _ (show m ≠ 0 from h.pos.ne')),
        Int.emod_add_mul_ediv]
    obtain ⟨v,hv⟩ := rem.trans e
    exact ⟨(⟨a,List.mem_toFinset.mpr ha⟩,v),hv.symm⟩

def mask (h : Good Dk c) (nonvoid : Nonvoid Dk) (d : ℤ) : Mask (Site c) where
  m := c.1
  pos := h.pos
  W := fun a => a.val.1
  Q := fun a => (a.val.1.1 % c.1,a.val.1.2 % c.1)
  U := fun a => tab d a.val.2
  fundamental := h.fundamental
  inside := fun _ => ⟨Int.emod_nonneg _ h.pos.ne',Int.emod_lt_of_pos _ h.pos,
    Int.emod_nonneg _ h.pos.ne',Int.emod_lt_of_pos _ h.pos⟩
  qinj := by
    intro a b eq
    dsimp only at eq
    apply h.unique
    let q := fun x : Cell => (x.1 / (c.1 : ℤ),x.2 / (c.1 : ℤ))
    have bound (z : Cell) : Aligned c.1 z (z.1 % c.1,z.2 % c.1) :=
      ⟨q z,by ext <;> simp [q,Int.emod_add_mul_ediv]⟩
    exact (bound _).trans (eq.symm ▸ (bound b.val.1).symm)
  diff := by
    intro a x y near bad
    obtain ⟨b,r,hb,hr,eq⟩ := h.diff _ (h.member a) x y near bad
    exact ⟨b,r,congrArg (tab d) hb,congrArg (tab d) hr,eq⟩
  both := by
    intro a k
    obtain ⟨x,hx⟩ := nonvoid _ (h.member a)
    exact ⟨x,(tab_bars _ _ _ _).mpr ⟨x,hx,Or.inl (zero_add _).symm⟩⟩

variable (nv : Nonvoid Dk) (d : ℤ)
include nv d

theorem assembled : Assembled (h.mask nv d) (fun a => a.val.2) (emit c) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hz
    exact ⟨⟨a,List.mem_toFinset.mpr ha⟩,x,hx,e.symm⟩
  · rintro ⟨a,x,hx,rfl⟩
    exact List.mem_flatMap.mpr ⟨a.val,site_mem a,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem common (X : Config) : (h.mask nv d).Common X ↔
    ∀ l ∈ rows Dk, ∀ z, count (tab d l) 1 X z = 1 := by
  constructor
  · intro hc l hl
    obtain ⟨a,rfl⟩ := h.occurs l hl
    exact hc a
  · exact fun hc a => hc _ (h.member a)

omit d in
theorem symmetry : Invariant (emit c) := by
  apply invariant_of_rotation (h.assembled nv 1)
  intro a
  obtain ⟨b,hb,e,f⟩ := (h.2.2.2.1 a.val (site_mem a)).2
  refine ⟨⟨b,List.mem_toFinset.mpr hb⟩,e,fun x hx => ?_⟩
  change J x ∈ b.2
  rw [f]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

theorem correct : Tiles (triple (emit c) (c.1*d)) ↔ Simultaneous Dk d := by
  have one := Mask.one_tile (h.assembled nv d) (fun a => tab_bars d a.val.2) (h.symmetry nv)
  exact one.trans (exists_congr (h.common nv d))

end Good
end QuarterTurns.Certificate
