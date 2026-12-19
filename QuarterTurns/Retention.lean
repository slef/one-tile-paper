import QuarterTurns.CircuitReduction
import LeanTrominoes.Tiling.Completion.CompletionPeriodicExtraction

/-! The common colour vector forces every prescribed footprint itself.
A bar meeting one copy cannot straddle two copies of that orbit because
the square period is at least six. No period enlargement is needed. -/
namespace QuarterTurns.Retention
open Square Source Rectangles Lift Read Periodic
open LeanTrominoes (Tromino)
open LeanTrominoes.PeriodicTrominoPrefill (repeatOffset)
open LeanTrominoes.CompletionPeriodic (HasIndependentPeriods)

variable {i : Input} {B : Set (Bool × Cell)} {n : ℤ}

theorem orbit_bit (h : Legal i) (f : Finset Cell) (hf : f ∈ i.prescribed .I) :
    ∃ t, ∀ z, word (data i) z t ↔ ∃ w ∈ f, Aligned (period i) z w := by
  obtain ⟨p,hp,c,d,rfl⟩ := hf
  obtain ⟨a,ha,b,hb,u,hu⟩ := representative h (c,d)
  let k := Certificate.residue a b
  refine ⟨⟨row i k p,(mem_rows _ _).mpr ⟨a,ha,b,hb,p,hp,rfl⟩⟩,fun z => ?_⟩
  have move (v : Cell) :
      Aligned (period i) (repeatOffset i (c,d) + v) (repeatOffset i k + v) := by
    refine ⟨u,?_⟩
    rw [hu]; unfold k; abel
  change bit (period i) (row i k p) z ↔
    ∃ w ∈ (fp p).image (repeatOffset i (c,d) + ·), Aligned (period i) z w
  rw [rectangular]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨v,hv,rfl⟩ := (point _ _ _ _).mp hx
    exact ⟨_,Finset.mem_image.mpr ⟨v,hv,rfl⟩,e.trans (move v).symm⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_,(point _ _ _ _).mpr ⟨v,hv,rfl⟩,e.trans (move v)⟩

theorem near {f : Finset Cell} (hf : Tromino.I.IsFootprint f)
    {x y : Cell} (hx : x ∈ f) (hy : y ∈ f) : Near 2 x y := by
  obtain ⟨p,rfl⟩ := hf
  obtain ⟨j,rfl⟩ := (member p x).mp hx
  obtain ⟨k,rfl⟩ := (member p y).mp hy
  cases e : (center p).1 <;> simp [Near,barPoint,e] <;> omega

def pieces (B : Set (Bool × Cell)) := (fun b => fp (place b)) '' B

theorem complete {Y : Type} {c : Cell → Y} (tile : Respects c B) :
    Tromino.I.IsFootprintTiling Set.univ (pieces B) := by
  constructor
  · rintro _ ⟨b,_,rfl⟩
    exact ⟨⟨place b,rfl⟩,fun _ _ => trivial⟩
  · intro x _
    obtain ⟨⟨⟨b,hb⟩,j⟩,e⟩ := tile.1.2 x
    refine ⟨_,⟨⟨b,hb,rfl⟩,(inside b x).mpr ⟨j,e⟩⟩,?_⟩
    rintro _ ⟨⟨b',hb',rfl⟩,hx⟩
    obtain ⟨k,hk⟩ := (inside b' x).mp hx
    have same := tile.1.1 (a₁ := (⟨b',hb'⟩,k)) (a₂ := (⟨b,hb⟩,j)) (hk.trans e.symm)
    have beq : b' = b := congrArg (fun u : Entries B => u.1.val) same
    subst b'; rfl

theorem retained (h : Legal i) (tile : Respects (word (data i)) B) :
    i.prescribed .I ⊆ pieces B := by
  intro f hf
  obtain ⟨t,ht⟩ := orbit_bit h f hf
  have legal := (h.2.tilesInside f hf).1
  have sizeF : f.card = 3 := by
    obtain ⟨p,rfl⟩ := legal
    exact Tromino.I.card_placement_cells p
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
  obtain ⟨⟨⟨b,hb⟩,j⟩,e⟩ := tile.1.2 x
  have here : x ∈ fp (place b) := (inside b x).mpr ⟨j,e⟩
  refine ⟨b,hb,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨k,rfl⟩ := (inside b y).mp hy
    have same : word (data i) (barPoint 1 b k) = word (data i) x := by
      change barPoint 1 b j = x at e
      rw [← e,tile.2 b hb k,tile.2 b hb j]
    have yes := (ht x).mpr ⟨x,hx,0,by simp⟩
    obtain ⟨w,hw,aligned⟩ := (ht _).mp (by rw [same]; exact yes)
    have n₁ := near legal hx hw
    have n₂ := near (f := fp (place b)) ⟨place b,rfl⟩ hy here
    have large := (size h).1
    have close := Mask.small_eq aligned (by unfold Near at *; omega)
    rw [close]
    exact hw
  · exact le_of_eq (sizeF.trans (Tromino.I.card_placement_cells _).symm)

theorem shift (b : Bool) (x v : Cell) :
    (fp (place (b,x))).image (v + ·) = fp (place (b,x+v)) := by
  ext z
  rw [Finset.mem_image,inside]
  have add (j : Fin 3) : v + barPoint 1 (b,x) j = barPoint 1 (b,x+v) j := by
    simp only [barPoint]; abel
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨j,rfl⟩ := (inside _ _).mp hy
    exact ⟨j,(add j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,(inside _ _).mpr ⟨j,rfl⟩,add j⟩

theorem repeated (h : Repeats n B) (f : Finset Cell) (v : Cell) :
    f ∈ pieces B ↔ f.image (n • v + ·) ∈ pieces B := by
  constructor
  · rintro ⟨⟨b,x⟩,hx,rfl⟩
    exact ⟨(b,x+n • v),(h _ _ _).mpr hx,(shift b x _).symm⟩
  · rintro ⟨⟨b,x⟩,hx,he⟩
    have mem : (b,x - n • v) ∈ B := (h b _ v).mp (by simpa)
    refine ⟨(b,x-n • v),mem,?_⟩
    apply (Finset.image_inj (add_right_injective (n • v))).mp
    rw [shift,sub_add_cancel]
    exact he

theorem independent (hn : 0 < n) (h : Repeats n B) : HasIndependentPeriods (pieces B) := by
  refine ⟨(n,0),(0,n),by simp [hn.ne'],fun f a b => ?_⟩
  have eq : LeanTrominoes.Cell.add (LeanTrominoes.Cell.scale a (n,0))
      (LeanTrominoes.Cell.scale b (0,n)) = n • (a,b) := by
    simp [LeanTrominoes.Cell.add,LeanTrominoes.Cell.scale,mul_comm]
  rw [eq]
  exact repeated h f (a,b)

theorem periodic_completion (h : Legal i) (tile : Respects (word (data i)) B)
    (hn : 0 < n) (rep : Repeats n B) :
    ∃ completed, Tromino.I.IsFootprintTiling Set.univ completed ∧
      i.prescribed .I ⊆ completed ∧ HasIndependentPeriods completed :=
  ⟨pieces B,complete tile,retained h tile,independent hn rep⟩

end QuarterTurns.Retention
