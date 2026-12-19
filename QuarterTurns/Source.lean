import QuarterTurns.Read
import LeanTrominoes.Tiling.Completion.PeriodicTrominoCompletion

/-! Connect the centred bars of the reduction to the source problem,
including duplicate descriptions of prescribed footprints, overlapping
prefills and the rank check. -/
namespace QuarterTurns.Source
open Lift
open LeanTrominoes (Tromino Placement SquareSymmetry PeriodicTrominoPrefill)

abbrev Input := LeanTrominoes.PeriodicTrominoPrefill
abbrev Problem := LeanTrominoes.PeriodicTrominoPrefill.planeProblem .I
abbrev tiles (_ : Unit) := Tromino.I.cells

def vertical : SquareSymmetry → Bool
  | .rotate90 | .rotate270 | .reflectDiagonal | .reflectAntidiagonal => true
  | _ => false

def center (p : Placement Unit) : Bool × Cell :=
  (vertical p.symmetry, p.offset + p.symmetry.act (1,0))

def place (p : Bool × Cell) : Placement Unit :=
  if p.1 then ⟨(),.rotate90,p.2-(0,1)⟩ else ⟨(),.identity,p.2-(1,0)⟩

theorem center_place (p : Bool × Cell) : center (place p) = p := by
  rcases p with ⟨k,x⟩
  cases k <;> simp [center,place,vertical,SquareSymmetry.act]

theorem member (p : Placement Unit) (z : Cell) :
    z ∈ p.cells tiles ↔ ∃ j, barPoint 1 (center p) j = z := by
  rcases p with ⟨_,s,⟨x,y⟩⟩
  have three (q : Fin 3 → Prop) : (∃ i, q i) ↔ q 0 ∨ q 1 ∨ q 2 := by
    constructor
    · rintro ⟨i,hi⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> tauto
    · rintro (h|h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  rw [three]
  cases s <;> simp [Placement.cells,tiles,Tromino.cells,center,vertical,
    SquareSymmetry.act,barPoint,LeanTrominoes.Cell.add,Prod.ext_iff] <;> omega

theorem inside (p : Bool × Cell) (z : Cell) :
    z ∈ (place p).cells tiles ↔ ∃ j, barPoint 1 p j = z := by
  rw [member,center_place]

theorem injective (p : Bool × Cell) : Function.Injective (barPoint 1 p) := by
  rcases p with ⟨k,x⟩
  intro i j h
  cases k <;> simp [barPoint,Prod.ext_iff] at h <;> omega

theorem tileable_iff (R : Set Cell) : Tromino.I.Tileable R ↔ Partition 1 R := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨center '' P,?_,?_⟩
    · rintro ⟨⟨_,⟨p,hp,rfl⟩⟩,i⟩ ⟨⟨_,⟨q,hq,rfl⟩⟩,j⟩ he
      let z := barPoint 1 (center p) i
      have cp := (member p z).mpr ⟨i,rfl⟩
      have cq := (member q z).mpr ⟨j,he.symm⟩
      have eq := (hP.uniqueCover z (hP.tilesInside p hp z cp)).unique ⟨hp,cp⟩ ⟨hq,cq⟩
      subst q
      have : i = j := injective _ he
      subst j
      rfl
    · ext z
      constructor
      · rintro ⟨⟨⟨_,⟨p,hp,rfl⟩⟩,j⟩,rfl⟩
        exact hP.tilesInside p hp _ ((member p _).mpr ⟨j,rfl⟩)
      · intro hz
        obtain ⟨p,⟨hp,hc⟩,_⟩ := hP.uniqueCover z hz
        obtain ⟨j,he⟩ := (member p _).mp hc
        exact ⟨(⟨center p,p,hp,rfl⟩,j),he⟩
  · rintro ⟨B,hi,hr⟩
    refine ⟨place '' B,?_,?_⟩
    · rintro _ ⟨p,hp,rfl⟩ z hz
      obtain ⟨j,hj⟩ := (inside p z).mp hz
      rw [← hr]
      exact ⟨(⟨p,hp⟩,j),hj⟩
    · intro z hz
      rw [← hr] at hz
      obtain ⟨⟨⟨p,hp⟩,j⟩,he⟩ := hz
      refine ⟨place p, ⟨⟨p,hp,rfl⟩,(inside p _).mpr ⟨j,he⟩⟩,?_⟩
      rintro _ ⟨⟨q,hq,rfl⟩,hc⟩
      obtain ⟨k,hk⟩ := (inside q _).mp hc
      have eq := hi (a₁ := (⟨q,hq⟩,k)) (a₂ := (⟨p,hp⟩,j)) (hk.trans he.symm)
      exact congrArg (fun u : Entries B => place u.1.val) eq

def Legal (i : Input) : Prop :=
  (i.occupiedRegion .I).IsFullRank ∧
  Tromino.I.IsPartialTiling Set.univ (i.prescribed .I)

def Free (i : Input) : Set Cell := (i.occupiedRegion .I).carrierᶜ

theorem completion_iff (i : Input) :
    Problem i ↔ Legal i ∧ Partition 1 (Free i) := by
  rw [Problem,LeanTrominoes.PeriodicTrominoPrefill.planeProblem_iff, tileable_iff]
  exact and_assoc.symm


open Read

theorem middle (p : Bool × Cell) : barPoint 1 p 1 = p.2 := by
  simp [barPoint,show ((0,0) : Cell) = 0 from rfl]

/-- Restricting a respecting tiling to any one colour class. -/
theorem restrict {Y : Type} {c : Cell → Y} {B : Set (Bool × Cell)}
    (h : Respects c B) (v : Y) : Partition 1 {z | c z = v} := by
  let A := {p | p ∈ B ∧ c p.2 = v}
  refine ⟨A,?_,?_⟩
  · rintro ⟨⟨p,hp⟩,j⟩ ⟨⟨q,hq⟩,k⟩ he
    have eq := h.1.1 (a₁ := (⟨p,hp.1⟩,j)) (a₂ := (⟨q,hq.1⟩,k)) he
    simpa [Entries,Subtype.ext_iff] using eq
  · ext z
    constructor
    · rintro ⟨⟨⟨p,hp⟩,j⟩,rfl⟩
      exact (h.2 p hp.1 j).trans hp.2
    · intro hz
      obtain ⟨⟨⟨p,hp⟩,j⟩,rfl⟩ := h.1.2 z
      exact ⟨(⟨p,hp,(h.2 p hp j).symm.trans hz⟩,j),rfl⟩

/-- At the common vertex only the free class must be distinguished for
soundness. For completeness every prescribed footprint must be monochromatic. -/
theorem common_vertex {Y : Type} (i : Input) (c : Cell → Y) (v : Y)
    (free : ∀ z, z ∈ Free i ↔ c z = v)
    (constant : ∀ f ∈ i.prescribed .I, ∀ x ∈ f, ∀ y ∈ f, c x = c y) :
    Problem i ↔ Legal i ∧ ∃ B, Respects c B := by
  classical
  constructor
  · intro h
    obtain ⟨legal,_⟩ := (completion_iff i).mp h
    obtain ⟨_,chosen,hc,sub⟩ := h
    have mono : ∀ f ∈ chosen, ∀ x ∈ f, ∀ y ∈ f, c x = c y := by
      intro f hf x hx y hy
      by_cases hp : f ∈ i.prescribed .I
      · exact constant f hp x hx y hy
      have inside' := ((hc.remove sub).tilesInside f ⟨hf,hp⟩).2
      have aux (z) (hz : z ∈ f) : c z = v := by
        apply (free z).mp
        have hn := (inside' z hz).2
        rw [LeanTrominoes.PeriodicTrominoPrefill.occupied_eq_carrier] at hn
        exact hn
      exact (aux x hx).trans (aux y hy).symm
    have rep (f : ↥chosen) : ∃ p : Bool × Cell,
        ∀ x, x ∈ f.val ↔ ∃ j, barPoint 1 p j = x := by
      obtain ⟨p,hp⟩ := (hc.tilesInside f.val f.property).1
      refine ⟨center p,fun x => ?_⟩
      rw [← hp]; exact member p x
    choose p spec using rep
    refine ⟨legal, Set.range p, ⟨?_,?_⟩,?_⟩
    · rintro ⟨⟨_,⟨f,rfl⟩⟩,j⟩ ⟨⟨_,⟨g,rfl⟩⟩,k⟩ he
      let z := barPoint 1 (p f) j
      have fg : f = g := Subtype.ext ((hc.uniqueCover z trivial).unique
        ⟨f.property,(spec f z).mpr ⟨j,rfl⟩⟩ ⟨g.property,(spec g z).mpr ⟨k,he.symm⟩⟩)
      subst g
      have : j = k := injective _ he
      subst k
      rfl
    · intro z
      obtain ⟨f,⟨hf,hz⟩,_⟩ := hc.uniqueCover z trivial
      obtain ⟨j,e⟩ := (spec ⟨f,hf⟩ z).mp hz
      exact ⟨(⟨_,⟨⟨f,hf⟩,rfl⟩⟩,j),e⟩
    · rintro _ ⟨f,rfl⟩ j
      exact mono _ f.property _ ((spec f _).mpr ⟨j,rfl⟩)
        _ ((spec f _).mpr ⟨1,middle _⟩)
  · rintro ⟨legal,B,hB⟩
    apply (completion_iff i).mpr
    have he : Free i = {z | c z = v} := Set.ext free
    exact ⟨legal,he.symm ▸ restrict hB v⟩

end QuarterTurns.Source
