import QuarterTurns.KeyGrid

/-! Reduction from quarter-turn tilings to tilings allowing all eight
lattice isometries, by replacing each occupied cell with the four-key tile. -/
namespace QuarterTurns.FourKey
open LeanTrominoes.Computability

abbrev Pose := Bool × ℕ × Cell

def cover (s : Shape) (r : Pose) (z : Cell) :=
  r.2.1 < 4 ∧ ∃ x ∈ s, r.2.2 + linear r.1 (turns r.2.1 x) = z

def Exact (s : Shape) (P : Set Pose) := ∀ z, ∃! r, r ∈ P ∧ cover s r z
def GridTiles (s : Shape) := ∃ P, Exact s P

theorem allow {s : Shape} (h : Tiles s) : GridTiles s := by
  obtain ⟨P,hP⟩ := h
  refine ⟨Prod.mk false '' P, fun z => ?_⟩
  obtain ⟨p,⟨hp,hc⟩,hu⟩ := hP z
  refine ⟨_,⟨⟨_,hp,rfl⟩,hc⟩,?_⟩
  rintro _ ⟨⟨q,hq,rfl⟩,h⟩
  exact congrArg (Prod.mk false) (hu _ ⟨hq,h⟩)

def reflect (r : Pose) : Pose := (!r.1,r.2.1,linear true r.2.2)

theorem mirrored (s : Shape) (r : Pose) (z : Cell) :
    cover s (reflect r) (linear true z) ↔ cover s r z := by
  rcases r with ⟨b,k,t⟩
  simp only [cover,reflect]
  refine and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
  cases b <;> simp [linear,Prod.ext_iff] <;> omega

theorem normalize {s : Shape} (h : GridTiles s) :
    ∃ P, Exact s P ∧ ∃ k t, (false,k,t) ∈ P ∧ cover s (false,k,t) 0 := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨⟨b,k,t⟩,⟨hp,hc⟩,_⟩ := hP 0
  cases b
  · exact ⟨P,hP,k,t,hp,hc⟩
  refine ⟨reflect '' P, ?_, k, linear true t, ⟨_,hp,rfl⟩,?_⟩
  · intro z
    let x := linear true z
    have ex : linear true x = z := by simp [x,linear]
    rw [← ex]
    obtain ⟨r,⟨hr,e⟩,hu⟩ := hP x
    refine ⟨_,⟨⟨_,hr,rfl⟩,(mirrored _ _ _).mpr e⟩,?_⟩
    rintro _ ⟨⟨u,hu',rfl⟩,e'⟩
    exact congrArg reflect (hu u ⟨hu',(mirrored _ _ _).mp e'⟩)
  · have e := (mirrored _ _ _).mpr hc
    rw [show linear true 0 = 0 by simp [linear,Prod.ext_iff]] at e
    exact e

def anchor (r : Pose) (x : Cell) : Key :=
  (r.1,r.2.2 + linear r.1 (scale (turns r.2.1 x)) - mirror r.1 (adjust r.2.1))

theorem anchor_eq (r : Pose) (x p : Cell) :
    (anchor r x).2 + mirror (anchor r x).1 (rotate r.2.1 p) =
      r.2.2 + linear r.1 (turns r.2.1 (scale x + p)) := by
  rcases r with ⟨b,k,t⟩
  rcases k with _|_|_|k <;> cases b <;>
    simp [anchor,mirror,linear,scale,rotate,adjust,turns,J,Prod.ext_iff] <;> omega

theorem cover_iff (s : Shape) (r : Pose) (z : Cell) :
    cover (replace s) r z ↔ r.2.1 < 4 ∧ ∃ x ∈ s, hit (anchor r x) z := by
  constructor
  · rintro ⟨hk,q,hq,eq⟩
    obtain ⟨x,hx,p,hp,rfl⟩ := (mem_replace _ _).mp hq
    exact ⟨hk,x,hx,_,rotate_mem _ hp,(anchor_eq _ _ _).trans eq⟩
  · rintro ⟨hk,x,hx,p,hp,eq⟩
    obtain ⟨q,hq,rfl⟩ := rotate_onto r.2.1 hp
    exact ⟨hk,_,(mem_replace _ _).mpr ⟨_,hx,_,hq,rfl⟩,(anchor_eq _ _ _).symm.trans eq⟩

theorem key_index {r : Pose} {x z : Cell} (h : hit (anchor r x) z) :
    turns r.2.1 x = index (linear r.1 (z-r.2.2) + adjust r.2.1) := by
  obtain ⟨p,hp,rfl⟩ := h
  refine (fundamental _ _).mp ⟨p,hp,?_⟩
  rcases r with ⟨b,k,t⟩
  cases b <;> simp [anchor,mirror,linear,Prod.ext_iff] <;> omega

def pieces (s : Shape) (P : Set Pose) : Set Key :=
  {q | ∃ r ∈ P, r.2.1 < 4 ∧ ∃ x ∈ s, anchor r x = q}

theorem layout {s : Shape} {P : Set Pose} (h : Exact (replace s) P) :
    Layout (pieces s P) := by
  intro z
  obtain ⟨r,⟨hr,hc⟩,hu⟩ := h z
  obtain ⟨hk,x,hx,hz⟩ := (cover_iff _ _ _).mp hc
  refine ⟨_,⟨⟨_,hr,hk,_,hx,rfl⟩,hz⟩,?_⟩
  rintro _ ⟨⟨u,hp,hl,y,hy,rfl⟩,he⟩
  have eq := hu u ⟨hp,(cover_iff _ _ _).mpr ⟨hl,_,hy,he⟩⟩
  subst u
  unfold anchor
  rw [key_index he,key_index hz]

def embed (a : Cell) (p : ℕ × Cell) : Pose := (false,p.1,a + scale p.2 + adjust p.1)

theorem embed_inj (a : Cell) : Function.Injective (embed a) := by
  rintro ⟨k,t⟩ ⟨l,u⟩ eq
  obtain ⟨rfl,e⟩ := (Prod.mk.inj eq).2 |> Prod.mk.inj
  simp [scale,Prod.ext_iff] at e ⊢
  omega

theorem common {s : Shape} {p : ℕ × Cell} {w : Cell} (a : Cell) (hc : Covers s p w) :
    cover (replace s) (embed a p) (a + scale w + (7,2)) := by
  obtain ⟨hk,x,hx,rfl⟩ := hc
  refine (cover_iff _ _ _).mpr ⟨hk,x,hx,_,wall.1,?_⟩
  simp [anchor,embed,linear,mirror,scale,Prod.ext_iff]
  omega

theorem recover {s : Shape} (h : GridTiles (replace s)) : Tiles s := by
  obtain ⟨P,hP,k,t,hp,hc⟩ := normalize h
  obtain ⟨hk,x,hx,_⟩ := (cover_iff _ _ _).mp hc
  let a := (anchor (false,k,t) x).2
  have ha : (false,a) ∈ pieces s P := ⟨_,hp,hk,x,hx,rfl⟩
  refine ⟨embed a ⁻¹' P, fun w => ?_⟩
  obtain ⟨⟨b,l,u⟩,hu,hl,y,hy,he⟩ := grid (layout hP) ha w
  have hb : b = false := (Prod.mk.inj he).1
  subst b
  let p := (l,w - turns l y)
  have ep : embed a p = (false,l,u) := by
    simp [embed,p,anchor,linear,mirror,scale,Prod.ext_iff] at he ⊢
    omega
  have hp' : embed a p ∈ P := ep.symm ▸ hu
  have hc' : Covers s p w := ⟨hl,y,hy,sub_add_cancel _ _⟩
  refine ⟨p,⟨hp',hc'⟩,?_⟩
  rintro q ⟨hq,hq'⟩
  exact embed_inj a ((hP _).unique ⟨hq,common a hq'⟩ ⟨hp',common a hc'⟩)

theorem correct (s : Shape) : Tiles s ↔ GridTiles (replace s) :=
  ⟨fun h => allow (lift h),recover⟩

theorem proper (s : Shape) : Tiles s ↔ Tiles (replace s) :=
  ⟨lift,fun h => recover (allow h)⟩

theorem reduction : Tiles ≤₀ GridTiles := ⟨replace,replace_pr.to_comp,correct⟩

end QuarterTurns.FourKey
