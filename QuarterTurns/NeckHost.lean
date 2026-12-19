import QuarterTurns.NeckMotion
import Mathlib.Topology.Instances.Real.Lemmas

/-! Local forcing stated in terms of actual unions of closed pixels.
The middle neck rectangle is disjoint from the host. A copy touching
this rectangle and avoiding the host interior must be the canonical
bottom neighbor, with positive determinant. -/
namespace QuarterTurns.FourKey

def solid (s : Shape) : Set (ℝ × ℝ) :=
  {z | ∃ p ∈ s, |z.1 - p.1| ≤ 1/2 ∧ |z.2 - p.2| ≤ 1/2}

def neck : Set (ℝ × ℝ) := {z | |z.1 - 8| < 1/2 ∧ |z.2 - 2| < 1/4}

def walls : Set (ℝ × ℝ) :=
  {z | |z.1 - 8| < 5/2 ∧ |z.2 - 2| < 5/2 ∧ 1/2 < |z.1 - 8|}

theorem wall_cells (i j : ℤ) (hi : 6 ≤ i ∧ i < 11 ∧ i ≠ 8) (hj : 0 ≤ j ∧ j < 5) :
    (i,j) ∈ tile := by
  apply (mem_tile _).mpr
  refine ⟨(i,j),by simp [inside]; omega,?_⟩
  have eq : jump (i,j) = 0 := by
    simp [jump,cut,Prod.ext_iff]
    split_ifs <;> omega
  rw [pixel,eq]
  simp [scale]

theorem walls_inside : walls ⊆ interior (solid tile) := by
  apply interior_maximal
  · rintro ⟨x,y⟩ ⟨hx,hy,hout⟩
    rw [abs_lt] at hx hy
    let i := ⌊x + 1/2⌋
    let j := ⌊y + 1/2⌋
    have round (a : ℝ) : |a - (⌊a+1/2⌋ : ℝ)| ≤ 1/2 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (a+1/2),Int.lt_floor_add_one (a+1/2)]
    refine ⟨(i,j),wall_cells i j ⟨?_,?_,?_⟩ ⟨?_,?_⟩,round x,round y⟩
    · apply Int.le_floor.mpr; norm_num; linarith
    · apply Int.floor_lt.mpr; norm_num; linarith
    · intro he
      have hh : |x - i| ≤ 1/2 := round x
      rw [he] at hh
      norm_num at hh
      exact (not_lt.mpr hh) hout
    · apply Int.le_floor.mpr; norm_num; linarith
    · apply Int.floor_lt.mpr; norm_num; linarith
  · exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.sub continuous_const).abs))

theorem pixel_inside {p : Cell} (hp : p ∈ tile) :
    {z : ℝ × ℝ | |z.1 - p.1| < 1/2 ∧ |z.2 - p.2| < 1/2} ⊆ interior (solid tile) :=
  interior_maximal (fun _ hz => ⟨p,hp,hz.1.le,hz.2.le⟩)
    ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const))

theorem neck_empty : Disjoint neck (solid tile) := by
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨⟨i,j⟩,h,hi,hj⟩
  simp only [abs_lt,abs_le] at hx hy hi hj
  have a : (7 : ℝ) < i ∧ (i : ℝ) < 9 := by constructor <;> linarith
  have b : (1 : ℝ) < j ∧ (j : ℝ) < 3 := by constructor <;> linarith
  have aa : 7 < i ∧ i < 9 := by exact_mod_cast a
  have bb : 1 < j ∧ j < 3 := by exact_mod_cast b
  rw [show i = 8 by omega,show j = 2 by omega] at h
  exact wall.2.2.2.2.2.2.2.2 h

namespace Motion
variable (M : Motion)

def placed : Set (ℝ × ℝ) :=
  {z | ∃ p ∈ tile, ∃ u v : ℝ, |u| ≤ 1/2 ∧ |v| ≤ 1/2 ∧
    z = (M.X p + M.d * (M.c*u - M.s*v),M.Y p + M.s*u + M.c*v)}

theorem clear (avoid : Disjoint M.placed (interior (solid tile))) : M.ClearOfHost := by
  intro p hp u v hu hv
  have h := Set.disjoint_left.mp avoid (show
      (M.X p + M.d * (M.c*u - M.s*v),M.Y p + M.s*u + M.c*v) ∈ M.placed from
      ⟨p,hp,u,v,hu,hv,rfl⟩)
  exact ⟨fun hx hy => le_of_not_gt fun gt => h (walls_inside ⟨hx,hy,gt⟩),
    fun _ hq e => h (pixel_inside hq e)⟩

theorem local_forcing (avoid : Disjoint M.placed (interior (solid tile)))
    (hit : (M.placed ∩ neck).Nonempty) :
    M.d = 1 ∧ ∃ k : ℕ, k < 4 ∧ ∀ q,
      M.X q = ((rotate k q).1 : ℝ) ∧ M.Y q = -30 + (rotate k q).2 := by
  obtain ⟨z,⟨p,hp,u,v,hu,hv,rfl⟩,h⟩ := hit
  exact M.rigidity (M.clear avoid) hp ⟨u,v,hu,hv,h⟩

theorem boxes (ax : Cardinal M.c M.s) (hd : M.d = 1) (z : ℝ × ℝ) :
    z ∈ M.placed ↔ ∃ p ∈ tile, |z.1 - M.X p| ≤ 1/2 ∧ |z.2 - M.Y p| ≤ 1/2 := by
  constructor
  · rintro ⟨p,hp,u,v,hu,hv,rfl⟩
    refine ⟨p,hp,?_⟩
    rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩ <;>
      simp [hd,e,f,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] <;> grind
  · rintro ⟨p,hp,hx,hy⟩
    let x := z.1 - M.X p
    let y := z.2 - M.Y p
    refine ⟨p,hp,M.c*x + M.s*y,-M.s*x + M.c*y,?_⟩
    have hu : |x| ≤ 1/2 := hx
    have hv : |y| ≤ 1/2 := hy
    simp only [one_div] at hu hv
    rcases ax with ⟨e|e,f⟩|⟨e,f|f⟩ <;>
      simp [hd,e,f,hu,hv] <;> simp [x,y]

/-- The only possible placed set, in the coordinates of the host. -/
theorem neighbor (avoid : Disjoint M.placed (interior (solid tile)))
    (hit : (M.placed ∩ neck).Nonempty) :
    M.d = 1 ∧ M.placed = {z : ℝ × ℝ | (z.1,z.2+30) ∈ solid tile} := by
  obtain ⟨hd,k,_,eq⟩ := M.local_forcing avoid hit
  obtain ⟨z,⟨p,hp,u,v,hu,hv,rfl⟩,h⟩ := hit
  have ax := (M.axes (M.clear avoid) hp ⟨u,v,hu,hv,h⟩).1
  refine ⟨hd,?_⟩
  ext z
  rw [M.boxes ax hd]
  have same (q) : z.2 - M.Y q = z.2+30 - (rotate k q).2 := by rw [(eq q).2]; ring
  simp only [Set.mem_ofPred_eq,solid,fun q => (eq q).1,same]
  constructor
  · rintro ⟨q,hq,e⟩
    exact ⟨_,rotate_mem k hq,e⟩
  · rintro ⟨r,hr,e⟩
    obtain ⟨q,hq,rfl⟩ := rotate_onto k hr
    exact ⟨q,hq,e⟩

end Motion
end QuarterTurns.FourKey
