import OneTile.RealRecovery

/-! Transfer of two ℝ-linearly independent translational periods from a real
tiling of `replace s` back to a fully periodic lattice tiling of `s`. -/
namespace OneTile.FourKey
open Set

private theorem atKey_cover (z : Plane) : ∃ w : Cell, z ∈ atKey w := by
  let a : ℤ := ⌊z.1 + 1 / 2⌋
  let b : ℤ := ⌊z.2 + 1 / 2⌋
  have ha : |z.1 - (a : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (a : ℝ) ≤ z.1 + 1 / 2 := Int.floor_le _
    have h2 : z.1 + 1 / 2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have hb : |z.2 - (b : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : (b : ℝ) ≤ z.2 + 1 / 2 := Int.floor_le _
    have h2 : z.2 + 1 / 2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  obtain ⟨p, hp, he⟩ := (fundamental (a, b) (index (a, b))).mpr rfl
  refine ⟨index (a, b), (frame_solid 0 (scale (index (a, b))) tile z).mpr ⟨p, hp, ?_⟩⟩
  simp only [turns]
  rw [he]
  exact ⟨ha, hb⟩

private theorem every_part_landed {s : Shape} {P : Set Frame} {i : Parts s P}
    {A : Parts s P → Frame} (H : Mosaic A) (init : A i = Homeomorph.refl Plane)
    (j : Parts s P) : ∃ w : Cell, landed (A j) w := by
  have hp : pt (7, 2) ∈ interior (solid tile) := pixel_inside wall.1 (by norm_num [pt])
  have hz : A j (pt (7, 2)) ∈ interior (A j '' solid tile) := by
    rw [← (A j).image_interior]
    exact mem_image_of_mem _ hp
  obtain ⟨w, hw⟩ := atKey_cover (A j (pt (7, 2)))
  obtain ⟨l, hl⟩ := H.grid i init w
  have hl' : A j (pt (7, 2)) ∈ A l '' solid tile := by
    rw [landed_image hl]
    exact hw
  have heq : l = j := H.separate l j ⟨A j (pt (7, 2)), hl', hz⟩
  exact ⟨w, heq ▸ hl⟩

private theorem aligned_image (k : ℕ) (t : Cell) (s : Shape) :
    frame k (scale t + adjust k) '' solid (replace s) =
      ⋃ x ∈ s, atKey (t + turns k x) := by
  ext z
  simp only [mem_image, mem_iUnion]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := (split_solid s y).mp hy
    refine ⟨x, hx, ?_⟩
    have h1 : frame k (scale t + adjust k) y ∈
        ((frame 0 (scale x)).trans (frame k (scale t + adjust k))) '' solid tile := by
      rw [trans_image]
      exact mem_image_of_mem _ hyx
    rw [translate_comp, orient] at h1
    exact h1
  · rintro ⟨x, hx, hz⟩
    rw [← orient (t + turns k x) k, ← translate_comp, trans_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, (split_solid s y).mpr ⟨x, hx, hy⟩, rfl⟩

private theorem atKey_shift (x w : Cell) :
    (fun z : Plane => z + pt (scale w)) '' atKey x = atKey (x + w) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, hnear⟩ := (frame_solid 0 (scale x) tile y).mp hy
    refine (frame_solid 0 (scale (x + w)) tile _).mpr ⟨p, hp, ?_⟩
    simp only [Near, pt, scale, turns, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat] at hnear ⊢
    constructor
    · have : (y.1 + 30 * (w.1 : ℝ)) - (30 * ((x.1 : ℝ) + (w.1 : ℝ)) + (p.1 : ℝ)) =
          y.1 - (30 * (x.1 : ℝ) + (p.1 : ℝ)) := by ring
      simpa only [this] using hnear.1
    · have : (y.2 + 30 * (w.2 : ℝ)) - (30 * ((x.2 : ℝ) + (w.2 : ℝ)) + (p.2 : ℝ)) =
          y.2 - (30 * (x.2 : ℝ) + (p.2 : ℝ)) := by ring
      simpa only [this] using hnear.2
  · intro hz
    obtain ⟨p, hp, hnear⟩ := (frame_solid 0 (scale (x + w)) tile z).mp hz
    refine ⟨z - pt (scale w), (frame_solid 0 (scale x) tile _).mpr ⟨p, hp, ?_⟩, sub_add_cancel _ _⟩
    simp only [Near, pt, scale, turns, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hnear ⊢
    constructor
    · have : (z.1 - 30 * (w.1 : ℝ)) - (30 * (x.1 : ℝ) + (p.1 : ℝ)) =
          z.1 - (30 * ((x.1 : ℝ) + (w.1 : ℝ)) + (p.1 : ℝ)) := by ring
      simpa only [this] using hnear.1
    · have : (z.2 - 30 * (w.2 : ℝ)) - (30 * (x.2 : ℝ) + (p.2 : ℝ)) =
          z.2 - (30 * ((x.2 : ℝ) + (w.2 : ℝ)) + (p.2 : ℝ)) := by ring
      simpa only [this] using hnear.2

private theorem shift_eq_scale {X Y : Finset Cell} (hX : X.Nonempty) (hY : Y.Nonempty)
    {u : Plane}
    (h : (fun z : Plane => z + u) '' (⋃ x ∈ X, atKey x) = ⋃ y ∈ Y, atKey y) :
    ∃ w : Cell, u = pt (scale w) ∧ ∀ y, y ∈ Y ↔ y - w ∈ X := by
  classical
  let Tfin : Finset Cell := tile.toFinset
  have hTne : Tfin.Nonempty := ⟨(7, 2), List.mem_toFinset.mpr wall.1⟩
  let a₁ : ℤ := (Tfin.image Prod.fst).min' (hTne.image _)
  let a₂ : ℤ := (Tfin.image Prod.snd).min' (hTne.image _)
  have ha₁_mem : ∃ p ∈ tile, p.1 = a₁ := by
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hTne.image Prod.fst))
    exact ⟨p, List.mem_toFinset.mp hp, hpa⟩
  have ha₂_mem : ∃ p ∈ tile, p.2 = a₂ := by
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hTne.image Prod.snd))
    exact ⟨p, List.mem_toFinset.mp hp, hpa⟩
  have ha₁_le : ∀ p ∈ tile, a₁ ≤ p.1 := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))
  have ha₂_le : ∀ p ∈ tile, a₂ ≤ p.2 := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))
  let x₁ : ℤ := (X.image Prod.fst).min' (hX.image _)
  let x₂ : ℤ := (X.image Prod.snd).min' (hX.image _)
  let y₁ : ℤ := (Y.image Prod.fst).min' (hY.image _)
  let y₂ : ℤ := (Y.image Prod.snd).min' (hY.image _)
  have lb₁ (S : Finset Cell) (hS : S.Nonempty) (z : Plane) (hz : z ∈ ⋃ x ∈ S, atKey x) :
      30 * ((S.image Prod.fst).min' (hS.image _) : ℝ) + (a₁ : ℝ) - 1 / 2 ≤ z.1 := by
    simp only [mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    obtain ⟨p, hp, hnear⟩ := (frame_solid 0 (scale x) tile z).mp hzx
    have hxm : (S.image Prod.fst).min' (hS.image _) ≤ x.1 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    have hpm : a₁ ≤ p.1 := ha₁_le p hp
    have h1 := (abs_le.mp hnear.1).1
    simp only [pt, scale, turns, Prod.fst_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h1
    have hxm' : ((S.image Prod.fst).min' (hS.image _) : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hxm
    have hpm' : (a₁ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpm
    linarith
  have ach₁ (S : Finset Cell) (hS : S.Nonempty) :
      ∃ z ∈ ⋃ x ∈ S, atKey x,
        z.1 = 30 * ((S.image Prod.fst).min' (hS.image _) : ℝ) + (a₁ : ℝ) - 1 / 2 := by
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image Prod.fst))
    obtain ⟨p, hp, hpm⟩ := ha₁_mem
    refine ⟨(30 * (x.1 : ℝ) + (p.1 : ℝ) - 1 / 2, 30 * (x.2 : ℝ) + (p.2 : ℝ)), ?_, ?_⟩
    · simp only [mem_iUnion]
      refine ⟨x, hx, (frame_solid 0 (scale x) tile _).mpr ⟨p, hp, ?_⟩⟩
      simp only [Near, pt, scale, turns, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat]
      constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · simp [hxm, hpm]
  have lb₂ (S : Finset Cell) (hS : S.Nonempty) (z : Plane) (hz : z ∈ ⋃ x ∈ S, atKey x) :
      30 * ((S.image Prod.snd).min' (hS.image _) : ℝ) + (a₂ : ℝ) - 1 / 2 ≤ z.2 := by
    simp only [mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    obtain ⟨p, hp, hnear⟩ := (frame_solid 0 (scale x) tile z).mp hzx
    have hxm : (S.image Prod.snd).min' (hS.image _) ≤ x.2 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    have hpm : a₂ ≤ p.2 := ha₂_le p hp
    have h2 := (abs_le.mp hnear.2).1
    simp only [pt, scale, turns, Prod.snd_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h2
    have hxm' : ((S.image Prod.snd).min' (hS.image _) : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hxm
    have hpm' : (a₂ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hpm
    linarith
  have ach₂ (S : Finset Cell) (hS : S.Nonempty) :
      ∃ z ∈ ⋃ x ∈ S, atKey x,
        z.2 = 30 * ((S.image Prod.snd).min' (hS.image _) : ℝ) + (a₂ : ℝ) - 1 / 2 := by
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image Prod.snd))
    obtain ⟨p, hp, hpm⟩ := ha₂_mem
    refine ⟨(30 * (x.1 : ℝ) + (p.1 : ℝ), 30 * (x.2 : ℝ) + (p.2 : ℝ) - 1 / 2), ?_, ?_⟩
    · simp only [mem_iUnion]
      refine ⟨x, hx, (frame_solid 0 (scale x) tile _).mpr ⟨p, hp, ?_⟩⟩
      simp only [Near, pt, scale, turns, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat]
      constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · simp [hxm, hpm]
  have hu₁ : u.1 = 30 * ((y₁ - x₁ : ℤ) : ℝ) := by
    obtain ⟨zx, hzx, hzx1⟩ := ach₁ X hX
    obtain ⟨zy, hzy, hzy1⟩ := ach₁ Y hY
    have h1 : 30 * (y₁ : ℝ) + (a₁ : ℝ) - 1 / 2 ≤ zx.1 + u.1 := by
      have hm : zx + u ∈ ⋃ y ∈ Y, atKey y := h ▸ mem_image_of_mem _ hzx
      exact lb₁ Y hY (zx + u) hm
    have h2 : 30 * (x₁ : ℝ) + (a₁ : ℝ) - 1 / 2 + u.1 ≤ zy.1 := by
      have hm : zy ∈ (fun z : Plane => z + u) '' (⋃ x ∈ X, atKey x) := h.symm ▸ hzy
      obtain ⟨z', hz', rfl⟩ := hm
      have hlb := lb₁ X hX z' hz'
      change 30 * (x₁ : ℝ) + (a₁ : ℝ) - 1 / 2 + u.1 ≤ z'.1 + u.1
      linarith
    push_cast
    linarith
  have hu₂ : u.2 = 30 * ((y₂ - x₂ : ℤ) : ℝ) := by
    obtain ⟨zx, hzx, hzx2⟩ := ach₂ X hX
    obtain ⟨zy, hzy, hzy2⟩ := ach₂ Y hY
    have h1 : 30 * (y₂ : ℝ) + (a₂ : ℝ) - 1 / 2 ≤ zx.2 + u.2 := by
      have hm : zx + u ∈ ⋃ y ∈ Y, atKey y := h ▸ mem_image_of_mem _ hzx
      exact lb₂ Y hY (zx + u) hm
    have h2 : 30 * (x₂ : ℝ) + (a₂ : ℝ) - 1 / 2 + u.2 ≤ zy.2 := by
      have hm : zy ∈ (fun z : Plane => z + u) '' (⋃ x ∈ X, atKey x) := h.symm ▸ hzy
      obtain ⟨z', hz', rfl⟩ := hm
      have hlb := lb₂ X hX z' hz'
      change 30 * (x₂ : ℝ) + (a₂ : ℝ) - 1 / 2 + u.2 ≤ z'.2 + u.2
      linarith
    push_cast
    linarith
  let w : Cell := (y₁ - x₁, y₂ - x₂)
  have huw : u = pt (scale w) := by
    ext <;> simp [w, pt, scale, hu₁, hu₂]
  have hunion : (⋃ x ∈ X, atKey (x + w)) = ⋃ y ∈ Y, atKey y := by
    rw [← h, huw, image_iUnion₂]
    refine iUnion₂_congr fun x _ => (atKey_shift x w).symm
  refine ⟨w, huw, fun y => ?_⟩
  have hcore (c : Cell) : pt (scale c + (7, 2)) ∈ frame 0 (scale c) '' core := by
    refine ⟨pt (7, 2), ⟨(7, 2), wall.1, by norm_num [pt], by norm_num [pt]⟩, ?_⟩
    rw [frame_pt]; simp [turns]
  have hmem_atKey (c : Cell) : pt (scale c + (7, 2)) ∈ atKey c :=
    image_mono core_sub (hcore c)
  constructor
  · intro hy
    have hz : pt (scale y + (7, 2)) ∈ ⋃ x ∈ X, atKey (x + w) := by
      rw [hunion]
      exact mem_biUnion hy (hmem_atKey y)
    simp only [mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    have heq : y = x + w := key_unique (hcore y) hzx
    have : y - w = x := by rw [heq, add_sub_cancel_right]
    rwa [this]
  · intro hyx
    have hz : pt (scale y + (7, 2)) ∈ ⋃ y' ∈ Y, atKey y' := by
      rw [← hunion]
      have : (y - w) + w = y := sub_add_cancel y w
      exact mem_biUnion hyx (this.symm ▸ hmem_atKey y)
    simp only [mem_iUnion] at hz
    obtain ⟨y', hy', hzy'⟩ := hz
    have heq : y = y' := key_unique (hcore y) hzy'
    rwa [heq]

private theorem rigid_linear_part {f : Frame} (hf : Rigid f) :
    ∃ L : Plane → Plane,
      (∀ z w, f (z + w) = f z + L w) ∧
      (∀ u v, u.1 * v.2 - u.2 * v.1 ≠ 0 → (L u).1 * (L v).2 - (L u).2 * (L v).1 ≠ 0) := by
  obtain ⟨M, rfl⟩ := hf
  refine ⟨fun w => (M.d * (M.c * w.1 - M.s * w.2), M.s * w.1 + M.c * w.2), ?_, ?_⟩
  · intro z w
    change M.act (z + w) = M.act z + _
    simp [Motion.act, Prod.ext_iff]
    constructor <;> ring
  · intro u v hdet h0
    apply hdet
    have hfac :
        (M.d * (M.c * u.1 - M.s * u.2)) * (M.s * v.1 + M.c * v.2) -
          (M.s * u.1 + M.c * u.2) * (M.d * (M.c * v.1 - M.s * v.2)) =
        (M.d : ℝ) * (M.c ^ 2 + M.s ^ 2) * (u.1 * v.2 - u.2 * v.1) := by ring
    rw [hfac, M.norm, mul_one] at h0
    rcases M.sign with hd | hd <;> simp [hd] at h0 <;> linarith

/-- Any real tiling of `replace s` with two ℝ-linearly independent translational
periods yields a lattice tiling of `s` by lattice rigid motions with two
ℤ-linearly independent translational periods. -/
theorem recover_periodic_dense {s : Shape} {P : Set Frame} (rig : ∀ f ∈ P, Rigid f)
    (hdense : Dense (good (replace s) P)) {u v : Plane}
    (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hu : ∀ A, A ∈ (fun g : Frame => g '' solid (replace s)) '' P ↔
      (fun z : Plane => z + u) '' A ∈ (fun g : Frame => g '' solid (replace s)) '' P)
    (hv : ∀ A, A ∈ (fun g : Frame => g '' solid (replace s)) '' P ↔
      (fun z : Plane => z + v) '' A ∈ (fun g : Frame => g '' solid (replace s)) '' P) :
    ∃ T : Set (Set Cell),
      (∀ A ∈ T, ∃ (k : ℕ) (t : Cell), k < 4 ∧ A = {t + turns k x | x ∈ s}) ∧
      (∀ z : Cell, ∃! A ∈ T, z ∈ A) ∧
      ∃ wu wv : Cell, wu.1 * wv.2 - wu.2 * wv.1 ≠ 0 ∧
        (∀ A, A ∈ T ↔ {p + wu | p ∈ A} ∈ T) ∧
        (∀ A, A ∈ T ↔ {p + wv | p ∈ A} ∈ T) := by
  classical
  have hm := mosaic rig hdense
  obtain ⟨i, _⟩ := hm.fill univ isOpen_univ univ_nonempty
  have hsne : ∃ x, x ∈ s := ⟨i.2.val, i.2.property⟩
  let f := (part i).symm
  have hf : Rigid f := (hm.rigid i).symm
  let A (j : Parts s P) := (part j).trans f
  have H : Mosaic A := hm.move hf
  have init : A i = Homeomorph.refl Plane := Homeomorph.ext fun z => (part i).symm_apply_apply z
  let Q : Set (ℕ × Cell) :=
    {p | p.1 < 4 ∧ ∃ g : P, g.val.trans f = frame p.1 (scale p.2 + adjust p.1)}
  have hQ_tile : ∀ w : Cell, ∃! p, p ∈ Q ∧ Covers s p w := by
    intro w
    obtain ⟨⟨g, ⟨x, hx⟩⟩, k, hk, eq⟩ := H.grid i init w
    have eg : g.val.trans f = frame k (scale (w - turns k x) + adjust k) := unshift (x := x) eq
    refine ⟨(k, w - turns k x), ⟨⟨hk, g, eg⟩, hk, x, hx, sub_add_cancel _ _⟩, ?_⟩
    rintro ⟨l, t⟩ ⟨⟨_, b, eb⟩, hl, y, hy, ey⟩
    have hb : landed (A (b, ⟨y, hy⟩)) w := by
      refine ⟨l, hl, ?_⟩
      change (frame 0 (scale y)).trans (b.val.trans f) = _
      rw [eb, translate_comp, ey]
    have hh : (b, ⟨y, hy⟩) = ((g, ⟨x, hx⟩) : Parts s P) := H.same hb ⟨k, hk, eq⟩
    have be := (Prod.mk.inj hh).1
    subst b
    exact frame_inj hl hk (eb.symm.trans eg)
  have hP_aligned : ∀ g ∈ P, ∃ p ∈ Q, g.trans f = frame p.1 (scale p.2 + adjust p.1) := by
    intro g hg
    obtain ⟨x, hx⟩ := hsne
    obtain ⟨w, k, hk, eq⟩ := every_part_landed H init (⟨g, hg⟩, ⟨x, hx⟩)
    have eg : g.trans f = frame k (scale (w - turns k x) + adjust k) := unshift (x := x) eq
    exact ⟨(k, w - turns k x), ⟨hk, ⟨g, hg⟩, eg⟩, eg⟩
  let cellFin (p : ℕ × Cell) : Finset Cell := (s.map fun x => p.2 + turns p.1 x).toFinset
  have hcellFin_mem (p : ℕ × Cell) (c : Cell) :
      c ∈ cellFin p ↔ ∃ x ∈ s, p.2 + turns p.1 x = c := by
    simp [cellFin]
  have hcellFin_ne (p : ℕ × Cell) : (cellFin p).Nonempty := by
    obtain ⟨x, hx⟩ := hsne
    exact ⟨p.2 + turns p.1 x, (hcellFin_mem p _).mpr ⟨x, hx, rfl⟩⟩
  let normFamily : Set (Set Plane) := (fun g : Frame => (g.trans f) '' solid (replace s)) '' P
  have hnorm_iff (S : Set Plane) :
      S ∈ normFamily ↔ ∃ p ∈ Q, S = ⋃ c ∈ cellFin p, atKey c := by
    have hUnion (p : ℕ × Cell) :
        (⋃ x ∈ s, atKey (p.2 + turns p.1 x)) = ⋃ c ∈ cellFin p, atKey c := by
      ext z
      simp only [mem_iUnion, hcellFin_mem]
      constructor
      · rintro ⟨x, hx, hz⟩; exact ⟨p.2 + turns p.1 x, ⟨x, hx, rfl⟩, hz⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; exact ⟨x, hx, hz⟩
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨p, hpQ, hgf⟩ := hP_aligned g hg
      refine ⟨p, hpQ, ?_⟩
      dsimp only
      rw [hgf, aligned_image, hUnion]
    · rintro ⟨p, ⟨_, ⟨g, hg⟩, hgf⟩, rfl⟩
      refine ⟨g, hg, ?_⟩
      dsimp only
      rw [hgf, aligned_image, hUnion]
  obtain ⟨L, hL_add, hL_det⟩ := rigid_linear_part hf
  have hshift_norm (w₀ : Plane)
      (hw₀ : ∀ S, S ∈ (fun g : Frame => g '' solid (replace s)) '' P ↔
        (fun z : Plane => z + w₀) '' S ∈ (fun g : Frame => g '' solid (replace s)) '' P) :
      ∀ S, S ∈ normFamily ↔ (fun z : Plane => z + L w₀) '' S ∈ normFamily := by
    have hmap (S : Set Plane) :
        (fun z : Plane => z + L w₀) '' (f '' S) = f '' ((fun z : Plane => z + w₀) '' S) := by
      ext z
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y + w₀, ⟨y, hy, rfl⟩, hL_add y w₀⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨f y, ⟨y, hy, rfl⟩, (hL_add y w₀).symm⟩
    have hnf_eq (S : Set Plane) :
        S ∈ normFamily ↔ f.symm '' S ∈ (fun g : Frame => g '' solid (replace s)) '' P := by
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g, hg, ?_⟩
        dsimp only
        rw [trans_image, ← image_comp]
        simp
      · rintro ⟨g, hg, he⟩
        refine ⟨g, hg, ?_⟩
        dsimp only at he ⊢
        rw [trans_image, he, ← image_comp]
        simp
    intro S
    rw [hnf_eq S, hw₀ (f.symm '' S)]
    have hEq : f.symm '' ((fun z : Plane => z + L w₀) '' S) =
        (fun z : Plane => z + w₀) '' (f.symm '' S) := by
      have h1 := hmap (f.symm '' S)
      have h2 : f '' (f.symm '' S) = S := by
        rw [← image_comp]
        simp
      rw [h2] at h1
      rw [h1, ← image_comp]
      simp
    rw [hnf_eq, hEq]
  have hLu := hshift_norm u hu
  have hLv := hshift_norm v hv
  -- Extract the integer period vectors wu and wv.
  obtain ⟨p₀, ⟨hp₀Q, _⟩, _⟩ := hQ_tile (0, 0)
  have hp₀_mem : (⋃ c ∈ cellFin p₀, atKey c) ∈ normFamily := (hnorm_iff _).mpr ⟨p₀, hp₀Q, rfl⟩
  have extract_period (w₀ : Plane)
      (hw₀ : ∀ S, S ∈ normFamily ↔ (fun z : Plane => z + w₀) '' S ∈ normFamily) :
      ∃ w : Cell, w₀ = pt (scale w) ∧
        ∀ C, C ∈ (fun p => (cellFin p : Set Cell)) '' Q ↔
          {c + w | c ∈ C} ∈ (fun p => (cellFin p : Set Cell)) '' Q := by
    have hmem' := (hw₀ _).mp hp₀_mem
    obtain ⟨q₀, _, hq₀eq⟩ := (hnorm_iff _).mp hmem'
    obtain ⟨w, hww, _⟩ := shift_eq_scale (hcellFin_ne p₀) (hcellFin_ne q₀) hq₀eq
    refine ⟨w, hww, fun C => ?_⟩
    constructor
    · rintro ⟨p, hpQ, rfl⟩
      have hmemp : (⋃ c ∈ cellFin p, atKey c) ∈ normFamily := (hnorm_iff _).mpr ⟨p, hpQ, rfl⟩
      obtain ⟨q, hqQ, hqeq⟩ := (hnorm_iff _).mp ((hw₀ _).mp hmemp)
      obtain ⟨w', hw'eq, hiff⟩ := shift_eq_scale (hcellFin_ne p) (hcellFin_ne q) hqeq
      have hww' : w' = w := by
        have h1 : pt (scale w') = pt (scale w) := hw'eq.symm.trans hww
        have h2 := pt_inj h1
        simp [scale, Prod.ext_iff] at h2 ⊢
        omega
      subst hww'
      refine ⟨q, hqQ, ?_⟩
      ext c
      simp only [Finset.mem_coe, mem_ofPred_eq, hiff]
      constructor
      · intro hc; exact ⟨c - w', hc, sub_add_cancel c w'⟩
      · rintro ⟨d, hd, rfl⟩; simpa using hd
    · rintro ⟨q, hqQ, hCeq⟩
      have hmemq : (⋃ c ∈ cellFin q, atKey c) ∈ normFamily := (hnorm_iff _).mpr ⟨q, hqQ, rfl⟩
      have hpre : (fun z : Plane => z + w₀) '' ((fun z : Plane => z - w₀) ''
          (⋃ c ∈ cellFin q, atKey c)) = ⋃ c ∈ cellFin q, atKey c := by
        ext z
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hz; exact ⟨z - w₀, ⟨z, hz, rfl⟩, sub_add_cancel z w₀⟩
      have hmem_pre : (fun z : Plane => z - w₀) '' (⋃ c ∈ cellFin q, atKey c) ∈ normFamily :=
        (hw₀ _).mpr (hpre.symm ▸ hmemq)
      obtain ⟨p, hpQ, hpeq⟩ := (hnorm_iff _).mp hmem_pre
      have hshift_pq : (fun z : Plane => z + w₀) '' (⋃ c ∈ cellFin p, atKey c) =
          ⋃ c ∈ cellFin q, atKey c := by
        rw [← hpeq, hpre]
      obtain ⟨w', hw'eq, hiff⟩ := shift_eq_scale (hcellFin_ne p) (hcellFin_ne q) hshift_pq
      have hww' : w' = w := by
        have h1 : pt (scale w') = pt (scale w) := hw'eq.symm.trans hww
        have h2 := pt_inj h1
        simp [scale, Prod.ext_iff] at h2 ⊢
        omega
      subst hww'
      refine ⟨p, hpQ, ?_⟩
      dsimp only at hCeq ⊢
      ext c
      have h1 : c + w' ∈ (cellFin q : Set Cell) ↔ c + w' ∈ {d + w' | d ∈ C} := by
        rw [hCeq]
      simp only [Finset.mem_coe, hiff, add_sub_cancel_right, mem_ofPred_eq] at h1
      change c ∈ cellFin p ↔ c ∈ C
      rw [h1]
      constructor
      · rintro ⟨d, hd, hdw⟩
        have : d = c := add_right_cancel hdw
        rwa [← this]
      · intro hc; exact ⟨c, hc, rfl⟩
  obtain ⟨wu, hwu_eq, hwu_per⟩ := extract_period (L u) hLu
  obtain ⟨wv, hwv_eq, hwv_per⟩ := extract_period (L v) hLv
  have hdet_w : wu.1 * wv.2 - wu.2 * wv.1 ≠ 0 := by
    have hLdet := hL_det u v hdet
    rw [hwu_eq, hwv_eq] at hLdet
    simp only [pt, scale, Int.cast_mul, Int.cast_ofNat] at hLdet
    intro h0
    apply hLdet
    have h0' : (wu.1 : ℝ) * (wv.2 : ℝ) - (wu.2 : ℝ) * (wv.1 : ℝ) = 0 := by exact_mod_cast h0
    linear_combination 900 * h0'
  let Tlat : Set (Set Cell) := (fun p => (cellFin p : Set Cell)) '' Q
  refine ⟨Tlat, ?_, ?_, wu, wv, hdet_w, hwu_per, hwv_per⟩
  · rintro _ ⟨p, hpQ, rfl⟩
    refine ⟨p.1, p.2, hpQ.1, ?_⟩
    ext c; simp [hcellFin_mem]
  · intro z
    obtain ⟨p, ⟨hpQ, _, x, hx, hpx⟩, huniq⟩ := hQ_tile z
    refine ⟨(cellFin p : Set Cell), ⟨⟨p, hpQ, rfl⟩, (hcellFin_mem p z).mpr ⟨x, hx, hpx⟩⟩, ?_⟩
    rintro _ ⟨⟨q, hqQ, rfl⟩, hzq⟩
    obtain ⟨y, hy, hqy⟩ := (hcellFin_mem q z).mp hzq
    have hqp : q = p := huniq q ⟨hqQ, hqQ.1, y, hy, hqy⟩
    rw [hqp]

end OneTile.FourKey
