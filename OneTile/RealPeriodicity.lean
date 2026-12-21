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

/-- Any real tiling of `replace s` with a single nonzero translational period
yields a lattice tiling of `s` by lattice rigid motions with a single nonzero
integer translational period. -/
theorem recover_single_period_dense {s : Shape} {P : Set Frame} (rig : ∀ f ∈ P, Rigid f)
    (hdense : Dense (good (replace s) P)) {u : Plane} (hu_ne : u ≠ 0)
    (hu : ∀ A, A ∈ (fun g : Frame => g '' solid (replace s)) '' P ↔
      (fun z : Plane => z + u) '' A ∈ (fun g : Frame => g '' solid (replace s)) '' P) :
    ∃ T : Set (Set Cell),
      (∀ A ∈ T, ∃ (k : ℕ) (t : Cell), k < 4 ∧ A = {t + turns k x | x ∈ s}) ∧
      (∀ z : Cell, ∃! A ∈ T, z ∈ A) ∧
      ∃ wu : Cell, wu ≠ (0, 0) ∧
        (∀ A, A ∈ T ↔ {p + wu | p ∈ A} ∈ T) := by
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
  have hLu : ∀ S, S ∈ normFamily ↔ (fun z : Plane => z + L u) '' S ∈ normFamily := by
    have hmap (S : Set Plane) :
        (fun z : Plane => z + L u) '' (f '' S) = f '' ((fun z : Plane => z + u) '' S) := by
      ext z
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y + u, ⟨y, hy, rfl⟩, hL_add y u⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨f y, ⟨y, hy, rfl⟩, (hL_add y u).symm⟩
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
    rw [hnf_eq S, hu (f.symm '' S)]
    have hEq : f.symm '' ((fun z : Plane => z + L u) '' S) =
        (fun z : Plane => z + u) '' (f.symm '' S) := by
      have h1 := hmap (f.symm '' S)
      have h2 : f '' (f.symm '' S) = S := by rw [← image_comp]; simp
      rw [h2] at h1
      rw [h1, ← image_comp]
      simp
    rw [hnf_eq, hEq]
  obtain ⟨p₀, ⟨hp₀Q, _⟩, _⟩ := hQ_tile (0, 0)
  have hp₀_mem : (⋃ c ∈ cellFin p₀, atKey c) ∈ normFamily := (hnorm_iff _).mpr ⟨p₀, hp₀Q, rfl⟩
  have hmem' := (hLu _).mp hp₀_mem
  obtain ⟨q₀, _, hq₀eq⟩ := (hnorm_iff _).mp hmem'
  obtain ⟨wu, hwu_eq, _⟩ := shift_eq_scale (hcellFin_ne p₀) (hcellFin_ne q₀) hq₀eq
  have hwu_ne : wu ≠ (0, 0) := by
    intro h0
    have hLu0 : L u = 0 := by rw [hwu_eq, h0]; simp [scale, pt]
    have hdet0 : u.1 * (-u.2, u.1).2 - u.2 * (-u.2, u.1).1 ≠ 0 := by
      intro h
      have hsq : u.1 ^ 2 + u.2 ^ 2 = 0 := by dsimp at h; linarith
      have hu1 : u.1 = 0 := by nlinarith
      have hu2 : u.2 = 0 := by nlinarith
      exact hu_ne (Prod.ext hu1 hu2)
    have hLdet := hL_det u (-u.2, u.1) hdet0
    rw [hLu0] at hLdet
    exact hLdet (by simp)
  have hwu_per : ∀ C, C ∈ (fun p => (cellFin p : Set Cell)) '' Q ↔
      {c + wu | c ∈ C} ∈ (fun p => (cellFin p : Set Cell)) '' Q := by
    intro C
    constructor
    · rintro ⟨p, hpQ, rfl⟩
      have hmemp : (⋃ c ∈ cellFin p, atKey c) ∈ normFamily := (hnorm_iff _).mpr ⟨p, hpQ, rfl⟩
      obtain ⟨q, hqQ, hqeq⟩ := (hnorm_iff _).mp ((hLu _).mp hmemp)
      obtain ⟨w', hw'eq, hiff⟩ := shift_eq_scale (hcellFin_ne p) (hcellFin_ne q) hqeq
      have hww' : w' = wu := by
        have h1 : pt (scale w') = pt (scale wu) := hw'eq.symm.trans hwu_eq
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
      have hpre : (fun z : Plane => z + L u) '' ((fun z : Plane => z - L u) ''
          (⋃ c ∈ cellFin q, atKey c)) = ⋃ c ∈ cellFin q, atKey c := by
        ext z
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hz; exact ⟨z - L u, ⟨z, hz, rfl⟩, sub_add_cancel z (L u)⟩
      have hmem_pre : (fun z : Plane => z - L u) '' (⋃ c ∈ cellFin q, atKey c) ∈ normFamily :=
        (hLu _).mpr (hpre.symm ▸ hmemq)
      obtain ⟨p, hpQ, hpeq⟩ := (hnorm_iff _).mp hmem_pre
      have hshift_pq : (fun z : Plane => z + L u) '' (⋃ c ∈ cellFin p, atKey c) =
          ⋃ c ∈ cellFin q, atKey c := by rw [← hpeq, hpre]
      obtain ⟨w', hw'eq, hiff⟩ := shift_eq_scale (hcellFin_ne p) (hcellFin_ne q) hshift_pq
      have hww' : w' = wu := by
        have h1 : pt (scale w') = pt (scale wu) := hw'eq.symm.trans hwu_eq
        have h2 := pt_inj h1
        simp [scale, Prod.ext_iff] at h2 ⊢
        omega
      subst hww'
      refine ⟨p, hpQ, ?_⟩
      dsimp only at hCeq ⊢
      ext c
      have h1 : c + w' ∈ (cellFin q : Set Cell) ↔ c + w' ∈ {d + w' | d ∈ C} := by rw [hCeq]
      simp only [Finset.mem_coe, hiff, add_sub_cancel_right, mem_ofPred_eq] at h1
      change c ∈ cellFin p ↔ c ∈ C
      rw [h1]
      constructor
      · rintro ⟨d, hd, hdw⟩
        have : d = c := add_right_cancel hdw
        rwa [← this]
      · intro hc; exact ⟨c, hc, rfl⟩
  let Tlat : Set (Set Cell) := (fun p => (cellFin p : Set Cell)) '' Q
  refine ⟨Tlat, ?_, ?_, wu, hwu_ne, hwu_per⟩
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

/-- Cylinder pigeonhole theorem on `ℤ²`: any tiling by translates of finitely
many finite shapes with a single nonzero translational period `u` yields a
tiling by translates of those same tiles with two linearly independent periods
`u` and `w`. -/
theorem double_period_of_single_period {shapes : Finset (Finset Cell)}
    {T : Set (Set Cell)}
    (hT_shape : ∀ A ∈ T, ∃ S ∈ shapes, ∃ t : Cell, A = {p + t | p ∈ (S : Set Cell)})
    (hT_tile : ∀ z : Cell, ∃! A ∈ T, z ∈ A)
    {u : Cell} (hu_ne : u ≠ (0, 0))
    (hu : ∀ A, A ∈ T ↔ {p + u | p ∈ A} ∈ T) :
    ∃ T' : Set (Set Cell),
      (∀ A ∈ T', ∃ B ∈ T, ∃ t : Cell, A = {p + t | p ∈ B}) ∧
      (∀ z : Cell, ∃! A ∈ T', z ∈ A) ∧
      ∃ w : Cell, u.1 * w.2 - u.2 * w.1 ≠ 0 ∧
        (∀ A, A ∈ T' ↔ {p + u | p ∈ A} ∈ T') ∧
        (∀ A, A ∈ T' ↔ {p + w | p ∈ A} ∈ T') := by
  classical
  -- Step 1: Primitive direction `u₀` and unimodular partner `e` with `det(u₀, e) = 1`.
  let g : ℕ := Int.gcd u.1 u.2
  have hg_pos : 0 < g := by
    apply Int.gcd_pos_iff.mpr
    by_cases h1 : u.1 = 0
    · right
      intro h2
      exact hu_ne (Prod.ext h1 h2)
    · exact Or.inl h1
  have hg_ne : (g : ℤ) ≠ 0 := by omega
  have hbez : (g : ℤ) = u.1 * Int.gcdA u.1 u.2 + u.2 * Int.gcdB u.1 u.2 :=
    Int.gcd_eq_gcd_ab u.1 u.2
  let u₀ : Cell := (u.1 / (g : ℤ), u.2 / (g : ℤ))
  have hu1 : (g : ℤ) * u₀.1 = u.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left u.1 u.2)
  have hu2 : (g : ℤ) * u₀.2 = u.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right u.1 u.2)
  let e : Cell := (-Int.gcdB u.1 u.2, Int.gcdA u.1 u.2)
  have hdet1 : u₀.1 * e.2 - u₀.2 * e.1 = 1 := by
    have hmul : (g : ℤ) * (u₀.1 * e.2 - u₀.2 * e.1) = (g : ℤ) * 1 := by
      dsimp only [e]
      calc (g : ℤ) * (u₀.1 * Int.gcdA u.1 u.2 - u₀.2 * -Int.gcdB u.1 u.2)
          = ((g : ℤ) * u₀.1) * Int.gcdA u.1 u.2 + ((g : ℤ) * u₀.2) * Int.gcdB u.1 u.2 := by ring
        _ = u.1 * Int.gcdA u.1 u.2 + u.2 * Int.gcdB u.1 u.2 := by rw [hu1, hu2]
        _ = (g : ℤ) := hbez.symm
        _ = (g : ℤ) * 1 := by ring
    exact mul_left_cancel₀ hg_ne hmul
  let cS (z : Cell) : ℤ := z.1 * e.2 - z.2 * e.1
  let cK (z : Cell) : ℤ := u₀.1 * z.2 - u₀.2 * z.1
  have hcS_add (z₁ z₂ : Cell) : cS (z₁ + z₂) = cS z₁ + cS z₂ := by
    simp only [cS, Prod.fst_add, Prod.snd_add]; ring
  have hcK_add (z₁ z₂ : Cell) : cK (z₁ + z₂) = cK z₁ + cK z₂ := by
    simp only [cK, Prod.fst_add, Prod.snd_add]; ring
  have hcK_sub (z₁ z₂ : Cell) : cK (z₁ - z₂) = cK z₁ - cK z₂ := by
    simp only [cK, Prod.fst_sub, Prod.snd_sub]; ring
  have hcS_u : cS u = (g : ℤ) := by
    simp only [cS]
    calc u.1 * e.2 - u.2 * e.1
        = ((g : ℤ) * u₀.1) * e.2 - ((g : ℤ) * u₀.2) * e.1 := by rw [hu1, hu2]
      _ = (g : ℤ) * (u₀.1 * e.2 - u₀.2 * e.1) := by ring
      _ = (g : ℤ) := by rw [hdet1, mul_one]
  have hcK_u : cK u = 0 := by
    simp only [cK]
    calc u₀.1 * u.2 - u₀.2 * u.1
        = u₀.1 * ((g : ℤ) * u₀.2) - u₀.2 * ((g : ℤ) * u₀.1) := by rw [hu1, hu2]
      _ = 0 := by ring
  have hcS_e : cS e = 0 := by simp only [cS]; ring
  have hcK_e : cK e = 1 := hdet1
  have hbasis (z : Cell) : z = cS z • u₀ + cK z • e := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, cS, cK]
      linear_combination -z.1 * hdet1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, cS, cK]
      linear_combination -z.2 * hdet1
  have hu_eq : u = (g : ℤ) • u₀ := by
    ext <;> simp [zsmul_eq_mul, hu1, hu2]
  -- Step 2: Uniform `cK`-diameter bound `H` and helper `tileOf`, `relTile`.
  let H : ℕ := shapes.sup fun S => S.sup fun p => S.sup fun q => (cK p - cK q).natAbs
  have hH_bound {A : Set Cell} (hA : A ∈ T) {p q : Cell} (hp : p ∈ A) (hq : q ∈ A) :
      cK p - cK q ≤ (H : ℤ) := by
    obtain ⟨S, hS, t, rfl⟩ := hT_shape A hA
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hle1 : (cK p₀ - cK q₀).natAbs ≤ H :=
      le_trans (Finset.le_sup (f := fun q => (cK p₀ - cK q).natAbs) hq₀)
        (le_trans (Finset.le_sup (f := fun p => S.sup fun q => (cK p - cK q).natAbs) hp₀)
          (Finset.le_sup (f := fun S => S.sup fun p => S.sup fun q => (cK p - cK q).natAbs) hS))
    have hdiff : cK (p₀ + t) - cK (q₀ + t) = cK p₀ - cK q₀ := by
      rw [hcK_add, hcK_add]; ring
    rw [hdiff]
    have hle2 : cK p₀ - cK q₀ ≤ ((cK p₀ - cK q₀).natAbs : ℤ) := Int.le_natAbs
    omega
  -- Restrict to nonempty tiles in `T` (so every tile has a finite nonempty set of cells).
  let Tne : Set (Set Cell) := {A ∈ T | A.Nonempty}
  have hTne_tile (z : Cell) : ∃! A ∈ Tne, z ∈ A := by
    obtain ⟨A, ⟨hA, hzA⟩, huniq⟩ := hT_tile z
    exact ⟨A, ⟨⟨hA, ⟨z, hzA⟩⟩, hzA⟩, fun B ⟨⟨hB, _⟩, hzB⟩ => huniq B ⟨hB, hzB⟩⟩
  have hTne_u (A : Set Cell) : A ∈ Tne ↔ {p + u | p ∈ A} ∈ Tne := by
    constructor
    · rintro ⟨hA, z, hz⟩
      exact ⟨(hu A).mp hA, z + u, z, hz, rfl⟩
    · rintro ⟨hAu, z, p, hp, _⟩
      exact ⟨(hu A).mpr hAu, p, hp⟩
  have hTne_zsmul (m : ℤ) (A : Set Cell) : A ∈ Tne ↔ {p + m • u | p ∈ A} ∈ Tne := by
    induction m using Int.induction_on generalizing A with
    | zero =>
      have : {p + (0 : ℤ) • u | p ∈ A} = A := by ext x; simp
      rw [this]
    | succ k ih =>
      have hstep : {p + ((k : ℤ) + 1) • u | p ∈ A} = {q + u | q ∈ {p + (k : ℤ) • u | p ∈ A}} := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p + (k : ℤ) • u, ⟨p, hp, rfl⟩, by rw [add_smul, one_smul, add_assoc]⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, by rw [add_smul, one_smul, add_assoc]⟩
      rw [hstep, ← hTne_u, ← ih]
    | pred k ih =>
      have hstep : {q + u | q ∈ {p + (-(k : ℤ) - 1) • u | p ∈ A}} = {p + (-(k : ℤ)) • u | p ∈ A} := by
        ext x
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨p, hp, ?_⟩
          ext <;> simp [zsmul_eq_mul] <;> ring
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p + (-(k : ℤ) - 1) • u, ⟨p, hp, rfl⟩, ?_⟩
          ext <;> simp [zsmul_eq_mul] <;> ring
      rw [ih A, ← hstep, ← hTne_u]
  let tileOf (z : Cell) : Set Cell := Classical.choose (hTne_tile z)
  have htileOf_mem (z : Cell) : tileOf z ∈ Tne := (Classical.choose_spec (hTne_tile z)).1.1
  have htileOf_in (z : Cell) : z ∈ tileOf z := (Classical.choose_spec (hTne_tile z)).1.2
  have htileOf_uniq {z : Cell} {A : Set Cell} (hA : A ∈ Tne) (hz : z ∈ A) : A = tileOf z :=
    (Classical.choose_spec (hTne_tile z)).2 A ⟨hA, hz⟩
  have htileOf_shift_u (z : Cell) (m : ℤ) :
      tileOf (z + m • u) = {p + m • u | p ∈ tileOf z} := by
    symm
    apply htileOf_uniq ((hTne_zsmul m _).mp (htileOf_mem z))
    exact ⟨z, htileOf_in z, rfl⟩
  -- Step 3: Finite pool of relative tiles `relTile z = {p - z | p ∈ tileOf z}`.
  let relPool : Finset (Finset Cell) :=
    shapes.biUnion fun S => S.image fun q => S.image fun p => p - q
  have hrel_exists (z : Cell) : ∃ X ∈ relPool, (X : Set Cell) = {p - z | p ∈ tileOf z} := by
    obtain ⟨S, hS, t, hEq⟩ := hT_shape (tileOf z) (htileOf_mem z).1
    have hz : z ∈ {p + t | p ∈ (S : Set Cell)} := hEq ▸ htileOf_in z
    obtain ⟨q, hq, hqt⟩ := hz
    refine ⟨S.image fun p => p - q, ?_, ?_⟩
    · simp only [relPool, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨S, hS, q, hq, rfl⟩
    · ext x
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq, hEq]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p + t, ⟨p, hp, rfl⟩, by rw [← hqt]; abel⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by rw [← hqt]; abel⟩
  let relCode (z : Cell) : {X : Finset Cell // X ∈ relPool} :=
    ⟨Classical.choose (hrel_exists z), (Classical.choose_spec (hrel_exists z)).1⟩
  have hrelCode_eq (z : Cell) : ((relCode z).1 : Set Cell) = {p - z | p ∈ tileOf z} :=
    (Classical.choose_spec (hrel_exists z)).2
  have hrelCode_shift_u (z : Cell) (m : ℤ) : relCode (z + m • u) = relCode z := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [hrelCode_eq, hrelCode_eq, htileOf_shift_u]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by abel⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p + m • u, ⟨p, hp, rfl⟩, by abel⟩
  -- Step 4: Pigeonhole on `g × (H + 1)` collar slices along the cylinder.
  let slice (n : ℕ) : Fin g → Fin (H + 1) → {X : Finset Cell // X ∈ relPool} :=
    fun r j => relCode ((r.1 : ℤ) • u₀ + (((n * (H + 1) + j.1 : ℕ) : ℤ)) • e)
  obtain ⟨n₁, n₂, hne, hslice⟩ := Finite.exists_ne_map_eq_of_infinite slice
  have hlt_or : n₁ < n₂ ∨ n₂ < n₁ := lt_or_gt_of_ne hne
  obtain ⟨m₁, m₂, hm_lt, hslice'⟩ : ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ slice m₁ = slice m₂ := by
    rcases hlt_or with h | h
    · exact ⟨n₁, n₂, h, hslice⟩
    · exact ⟨n₂, n₁, h, hslice.symm⟩
  let k₁ : ℤ := (m₁ * (H + 1) : ℕ)
  let k₂ : ℤ := (m₂ * (H + 1) : ℕ)
  let d : ℤ := k₂ - k₁
  have hd_ge : (H : ℤ) + 1 ≤ d := by
    have hle : m₁ + 1 ≤ m₂ := hm_lt
    have hmul : (m₁ + 1) * (H + 1) ≤ m₂ * (H + 1) := Nat.mul_le_mul_right (H + 1) hle
    have hmulZ : ((m₁ + 1) * (H + 1) : ℤ) ≤ (m₂ * (H + 1) : ℤ) := by exact_mod_cast hmul
    simp only [d, k₁, k₂, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hmulZ ⊢
    linarith
  have hd_pos : 0 < d := by omega
  let w : Cell := d • e
  have hcK_w : cK w = d := by
    simp only [w, cK, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc u₀.1 * (d * e.2) - u₀.2 * (d * e.1)
        = d * (u₀.1 * e.2 - u₀.2 * e.1) := by ring
      _ = d := by rw [hdet1, mul_one]
  have hdet_uw : u.1 * w.2 - u.2 * w.1 ≠ 0 := by
    have hval : u.1 * w.2 - u.2 * w.1 = d * (g : ℤ) := by
      simp only [w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hsu : u.1 * e.2 - u.2 * e.1 = (g : ℤ) := hcS_u
      calc u.1 * (d * e.2) - u.2 * (d * e.1)
          = d * (u.1 * e.2 - u.2 * e.1) := by ring
        _ = d * (g : ℤ) := by rw [hsu]
    rw [hval]
    exact mul_ne_zero (by omega) hg_ne
  -- Collar equality: for `k₁ ≤ cK z ≤ k₁ + H`, `tileOf (z + w) = {p + w | p ∈ tileOf z}`.
  have hcollar (z : Cell) (hlo : k₁ ≤ cK z) (hhi : cK z ≤ k₁ + (H : ℤ)) :
      tileOf (z + w) = {p + w | p ∈ tileOf z} := by
    have hrel_eq : relCode (z + w) = relCode z := by
      let q : ℤ := (cS z) / (g : ℤ)
      let rZ : ℤ := (cS z) % (g : ℤ)
      have hr_nn : 0 ≤ rZ := Int.emod_nonneg _ hg_ne
      have hr_lt : rZ < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
      let r : Fin g := ⟨rZ.toNat, by omega⟩
      let j : Fin (H + 1) := ⟨(cK z - k₁).toNat, by omega⟩
      have hr_cast : (r.1 : ℤ) = rZ := Int.toNat_of_nonneg hr_nn
      have hj_cast : (j.1 : ℤ) = cK z - k₁ := Int.toNat_of_nonneg (by omega)
      have hdiv : q * (g : ℤ) + rZ = cS z := by
        have := Int.mul_ediv_add_emod (cS z) (g : ℤ)
        linarith
      have hz_decomp : z = ((r.1 : ℤ) • u₀ + (((m₁ * (H + 1) + j.1 : ℕ) : ℤ)) • e) + q • u := by
        conv_lhs => rw [hbasis z]
        rw [hu_eq, ← hdiv, hr_cast]
        have hk : (((m₁ * (H + 1) + j.1 : ℕ) : ℤ)) = cK z := by
          simp only [Nat.cast_add, hj_cast, k₁]; ring
        rw [hk]
        ext <;> simp [zsmul_eq_mul] <;> ring
      have hzw_decomp : z + w = ((r.1 : ℤ) • u₀ + (((m₂ * (H + 1) + j.1 : ℕ) : ℤ)) • e) + q • u := by
        rw [hz_decomp]
        have hk : (((m₂ * (H + 1) + j.1 : ℕ) : ℤ)) = (((m₁ * (H + 1) + j.1 : ℕ) : ℤ)) + d := by
          simp only [d, k₁, k₂, Nat.cast_add]; ring
        rw [hk]
        ext <;> simp [w, zsmul_eq_mul] <;> ring
      rw [hzw_decomp, hz_decomp, hrelCode_shift_u, hrelCode_shift_u]
      exact (congrFun (congrFun hslice' r) j).symm
    have hset : {p - (z + w) | p ∈ tileOf (z + w)} = {p - z | p ∈ tileOf z} := by
      rw [← hrelCode_eq, ← hrelCode_eq, hrel_eq]
    ext x
    constructor
    · intro hx
      have hmem : x - (z + w) ∈ {p - z | p ∈ tileOf z} := hset ▸ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpq⟩ := hmem
      refine ⟨p, hp, ?_⟩
      have : x - (z + w) + (z + w) = p - z + (z + w) := congrArg (· + (z + w)) hpq.symm
      simpa [sub_add_cancel, add_sub_cancel_left] using (by
        have h1 : x = p - z + (z + w) := by simpa [sub_add_cancel] using this
        rw [h1]; abel : p + w = x)
    · rintro ⟨p, hp, rfl⟩
      have hmem : p - z ∈ {q - (z + w) | q ∈ tileOf (z + w)} := hset.symm ▸ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := hmem
      have : q = p + w := by
        have h1 : q - (z + w) + (z + w) = p - z + (z + w) := congrArg (· + (z + w)) hqp
        have h2 : q = p - z + (z + w) := by simpa [sub_add_cancel] using h1
        rw [h2]; abel
      rwa [← this]
  -- Step 5: Define `kMin` for every `A ∈ Tne` and splice band `ℬ`.
  have hTne_fin (A : Set Cell) (hA : A ∈ Tne) : A.Finite := by
    obtain ⟨S, _, t, rfl⟩ := hT_shape A hA.1
    exact S.finite_toSet.image (· + t)
  have hkMin_ex (A : Set Cell) (hA : A ∈ Tne) :
      ∃ k : ℤ, (∃ z ∈ A, cK z = k) ∧ ∀ z ∈ A, k ≤ cK z := by
    let F : Finset Cell := (hTne_fin A hA).toFinset
    have hFne : (F.image cK).Nonempty := by
      obtain ⟨z, hz⟩ := hA.2
      exact ⟨cK z, Finset.mem_image.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz, rfl⟩⟩
    let k := (F.image cK).min' hFne
    refine ⟨k, ?_, ?_⟩
    · obtain ⟨z, hzF, hzk⟩ := Finset.mem_image.mp (Finset.min'_mem _ hFne)
      exact ⟨z, (Set.Finite.mem_toFinset _).mp hzF, hzk⟩
    · intro z hz
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz, rfl⟩)
  let kMin (A : Set Cell) : ℤ := if hA : A ∈ Tne then Classical.choose (hkMin_ex A hA) else 0
  have hkMin_att (A : Set Cell) (hA : A ∈ Tne) : ∃ z ∈ A, cK z = kMin A := by
    simp only [kMin, hA, ↓reduceDIte]
    exact (Classical.choose_spec (hkMin_ex A hA)).1
  have hkMin_le {A : Set Cell} (hA : A ∈ Tne) {z : Cell} (hz : z ∈ A) : kMin A ≤ cK z := by
    simp only [kMin, hA, ↓reduceDIte]
    exact (Classical.choose_spec (hkMin_ex A hA)).2 z hz
  have hkMin_upper {A : Set Cell} (hA : A ∈ Tne) {z : Cell} (hz : z ∈ A) :
      cK z ≤ kMin A + (H : ℤ) := by
    obtain ⟨z₀, hz₀, hkz₀⟩ := hkMin_att A hA
    have hle := hH_bound hA.1 hz hz₀
    omega
  have hkMin_shift {A : Set Cell} (hA : A ∈ Tne) {t : Cell} (hAt : {p + t | p ∈ A} ∈ Tne) :
      kMin {p + t | p ∈ A} = kMin A + cK t := by
    have h1 : kMin {p + t | p ∈ A} ≤ kMin A + cK t := by
      obtain ⟨z₀, hz₀, hkz₀⟩ := hkMin_att A hA
      have := hkMin_le hAt (z := z₀ + t) ⟨z₀, hz₀, rfl⟩
      rw [hcK_add, hkz₀] at this
      exact this
    have h2 : kMin A + cK t ≤ kMin {p + t | p ∈ A} := by
      obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hkz₀⟩ := hkMin_att _ hAt
      have := hkMin_le hA hz₀
      rw [hcK_add] at hkz₀
      omega
    omega
  let B : Set (Set Cell) := {A ∈ Tne | k₁ ≤ kMin A ∧ kMin A < k₂}
  let T' : Set (Set Cell) := {{p + m • w | p ∈ A} | (A ∈ B) (m : ℤ)}
  have hshift_zsmul_w (A : Set Cell) (m₁ m₂ : ℤ) :
      {p + m₂ • w | p ∈ {q + m₁ • w | q ∈ A}} = {q + (m₁ + m₂) • w | q ∈ A} := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [add_smul]; abel⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q + m₁ • w, ⟨q, hq, rfl⟩, by rw [add_smul]; abel⟩
  have hT'_unique_part (z : Cell) : ∃! X ∈ T', z ∈ X := by
    -- Existence
    let m : ℤ := (cK z - k₁) / d
    let z₀ : Cell := z - m • w
    have hz₀_k : k₁ ≤ cK z₀ ∧ cK z₀ < k₂ := by
      have hc : cK z₀ = cK z - m * d := by
        simp only [z₀, hcK_sub]
        have : cK (m • w) = m * d := by
          simp only [cK, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          calc u₀.1 * (m * w.2) - u₀.2 * (m * w.1)
              = m * cK w := by simp only [cK]; ring
            _ = m * d := by rw [hcK_w]
        rw [this]
      have hrem : cK z - k₁ = m * d + (cK z - k₁) % d := by
        have := Int.mul_ediv_add_emod (cK z - k₁) d
        linarith
      have hr0 : 0 ≤ (cK z - k₁) % d := Int.emod_nonneg _ (by omega)
      have hr1 : (cK z - k₁) % d < d := Int.emod_lt_of_pos _ hd_pos
      constructor <;> linarith
    let A := tileOf z₀
    have hA_ne : A ∈ Tne := htileOf_mem z₀
    have hz₀_A : z₀ ∈ A := htileOf_in z₀
    have hA_hi : kMin A < k₂ := lt_of_le_of_lt (hkMin_le hA_ne hz₀_A) hz₀_k.2
    have hA_lo_weak : k₁ - (H : ℤ) ≤ kMin A := by
      have := hkMin_upper hA_ne hz₀_A
      omega
    have hex : ∃ X ∈ T', z ∈ X := by
      by_cases hcase : k₁ ≤ kMin A
      · refine ⟨{p + m • w | p ∈ A}, ⟨A, ⟨hA_ne, hcase, hA_hi⟩, m, rfl⟩, ?_⟩
        exact ⟨z₀, hz₀_A, sub_add_cancel z (m • w)⟩
      · have hz₀_collar : cK z₀ ≤ k₁ + (H : ℤ) := by
          have := hkMin_upper hA_ne hz₀_A
          omega
        have hcol := hcollar z₀ hz₀_k.1 hz₀_collar
        let A' := tileOf (z₀ + w)
        have hA'_ne : A' ∈ Tne := htileOf_mem (z₀ + w)
        have hA'_kMin : kMin A' = kMin A + d := by
          have := hkMin_shift hA_ne (t := w) (hcol ▸ hA'_ne)
          rw [hcK_w] at this
          simpa [A', hcol] using this
        have hA'_B : A' ∈ B := ⟨hA'_ne, by omega, by omega⟩
        refine ⟨{p + (m - 1) • w | p ∈ A'}, ⟨A', hA'_B, m - 1, rfl⟩, ?_⟩
        refine ⟨z₀ + w, htileOf_in (z₀ + w), ?_⟩
        simp only [z₀]
        rw [sub_smul, one_smul]
        abel
    obtain ⟨X₀, hX₀, hzX₀⟩ := hex
    refine ⟨X₀, ⟨hX₀, hzX₀⟩, ?_⟩
    -- Uniqueness: show any two members of `T'` containing `z` are equal.
    have heq_of_mem {A₁ A₂ : Set Cell} {m₁ m₂ : ℤ}
        (hA₁ : A₁ ∈ B) (hA₂ : A₂ ∈ B)
        (hz₁ : z ∈ {p + m₁ • w | p ∈ A₁}) (hz₂ : z ∈ {p + m₂ • w | p ∈ A₂}) :
        {p + m₁ • w | p ∈ A₁} = {p + m₂ • w | p ∈ A₂} := by
      have hcK_smul (m : ℤ) : cK (m • w) = m * d := by
        simp only [cK, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc u₀.1 * (m * w.2) - u₀.2 * (m * w.1)
            = m * cK w := by simp only [cK]; ring
          _ = m * d := by rw [hcK_w]
      have hrange {A : Set Cell} {m : ℤ} (hA : A ∈ B) (hz : z ∈ {p + m • w | p ∈ A}) :
          k₁ + m * d ≤ cK z ∧ cK z < k₂ + m * d + (H : ℤ) := by
        obtain ⟨p, hp, rfl⟩ := hz
        rw [hcK_add, hcK_smul]
        have h1 := hkMin_le hA.1 hp
        have h2 := hkMin_upper hA.1 hp
        have ⟨hlo, hhi⟩ := hA.2
        omega
      have hr₁ := hrange hA₁ hz₁
      have hr₂ := hrange hA₂ hz₂
      have hstep_contra {A₁ A₂ : Set Cell} {m₁ m₂ : ℤ}
          (hA₁ : A₁ ∈ B) (hA₂ : A₂ ∈ B)
          (hz₁ : z ∈ {p + m₁ • w | p ∈ A₁}) (hz₂ : z ∈ {p + m₂ • w | p ∈ A₂})
          (hm : m₁ = m₂ + 1) : False := by
        subst hm
        obtain ⟨p₁, hp₁, hp₁eq⟩ := hz₁
        obtain ⟨p₂, hp₂, hp₂eq⟩ := hz₂
        have hp₂_eq : p₂ = p₁ + w := by
          have h1 : p₁ + (m₂ + 1) • w = p₂ + m₂ • w := hp₁eq.trans hp₂eq.symm
          have h2 : p₁ + w + m₂ • w = p₂ + m₂ • w := by
            rw [add_smul, one_smul] at h1
            rw [← h1]; abel
          exact (add_right_cancel h2).symm
        have hp₁_lo : k₁ ≤ cK p₁ := le_trans hA₁.2.1 (hkMin_le hA₁.1 hp₁)
        have hp₁_hi : cK p₁ ≤ k₁ + (H : ℤ) := by
          have h2 := hkMin_upper hA₂.1 hp₂
          rw [hp₂_eq, hcK_add, hcK_w] at h2
          have := hA₂.2.2
          omega
        have hA₁_tile : A₁ = tileOf p₁ := htileOf_uniq hA₁.1 hp₁
        have hcol := hcollar p₁ hp₁_lo hp₁_hi
        have hA₂_tile : A₂ = tileOf (p₁ + w) := htileOf_uniq hA₂.1 (hp₂_eq ▸ hp₂)
        rw [hcol, ← hA₁_tile] at hA₂_tile
        have hkmin2 : kMin A₂ = kMin A₁ + d := by
          have := hkMin_shift hA₁.1 (t := w) (hA₂_tile ▸ hA₂.1)
          rw [hcK_w] at this
          simpa [hA₂_tile] using this
        have := hA₁.2.1
        have := hA₂.2.2
        omega
      have hdiff : m₁ = m₂ ∨ m₁ = m₂ + 1 ∨ m₂ = m₁ + 1 := by
        have h1 : (m₁ - m₂) * d < d + (H : ℤ) := by
          have : k₁ + m₁ * d < k₂ + m₂ * d + (H : ℤ) := lt_of_le_of_lt hr₁.1 hr₂.2
          simp only [d] at this ⊢; linarith
        have h2 : (m₂ - m₁) * d < d + (H : ℤ) := by
          have : k₁ + m₂ * d < k₂ + m₁ * d + (H : ℤ) := lt_of_le_of_lt hr₂.1 hr₁.2
          simp only [d] at this ⊢; linarith
        have hlt2 : m₁ - m₂ < 2 := by nlinarith
        have hgt2 : m₂ - m₁ < 2 := by nlinarith
        omega
      rcases hdiff with rfl | h | h
      · obtain ⟨p₁, hp₁, hp₁eq⟩ := hz₁
        obtain ⟨p₂, hp₂, hp₂eq⟩ := hz₂
        have hp_eq : p₁ = p₂ := add_right_cancel (hp₁eq.trans hp₂eq.symm)
        have hA_eq : A₁ = A₂ :=
          (htileOf_uniq hA₁.1 hp₁).trans (htileOf_uniq hA₂.1 (hp_eq ▸ hp₂)).symm
        rw [hA_eq]
      · exact False.elim (hstep_contra hA₁ hA₂ hz₁ hz₂ h)
      · exact False.elim (hstep_contra hA₂ hA₁ hz₂ hz₁ h)
    rintro X ⟨⟨A₁, hA₁, m₁, rfl⟩, hzX⟩
    rcases hX₀ with ⟨A₀, hA₀, m₀, rfl⟩
    exact heq_of_mem hA₁ hA₀ hzX hzX₀
  refine ⟨T', ?_, hT'_unique_part, w, hdet_uw, ?_, ?_⟩
  · rintro _ ⟨A, hA, m, rfl⟩
    exact ⟨A, hA.1.1, m • w, rfl⟩
  · intro X
    have hB_u (A : Set Cell) : A ∈ B ↔ {p + u | p ∈ A} ∈ B := by
      constructor
      · rintro ⟨hAne, hlo, hhi⟩
        have hAu : {p + u | p ∈ A} ∈ Tne := (hTne_u A).mp hAne
        have hk := hkMin_shift hAne hAu
        rw [hcK_u, add_zero] at hk
        exact ⟨hAu, hk ▸ hlo, hk ▸ hhi⟩
      · rintro ⟨hAu, hlo, hhi⟩
        have hAne : A ∈ Tne := (hTne_u A).mpr hAu
        have hk := hkMin_shift hAne hAu
        rw [hcK_u, add_zero] at hk
        exact ⟨hAne, hk ▸ hlo, hk ▸ hhi⟩
    have hcomm (A : Set Cell) (m : ℤ) :
        {p + u | p ∈ {q + m • w | q ∈ A}} = {p + m • w | p ∈ {q + u | q ∈ A}} := by
      ext x
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q + u, ⟨q, hq, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q + m • w, ⟨q, hq, rfl⟩, by abel⟩
    constructor
    · rintro ⟨A, hA, m, rfl⟩
      exact ⟨{q + u | q ∈ A}, (hB_u A).mp hA, m, (hcomm A m).symm⟩
    · rintro ⟨A', hA', m, hEq⟩
      let A := {q - u | q ∈ A'}
      have hAu : {q + u | q ∈ A} = A' := by
        ext x
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa [sub_add_cancel] using hq
        · intro hx; exact ⟨x - u, ⟨x, hx, rfl⟩, sub_add_cancel x u⟩
      have hA_B : A ∈ B := (hB_u A).mpr (hAu.symm ▸ hA')
      refine ⟨A, hA_B, m, ?_⟩
      ext x
      have h1 : x + u ∈ {p + u | p ∈ X} ↔ x + u ∈ {p + m • w | p ∈ A'} := by rw [hEq]
      have hL : x + u ∈ {p + u | p ∈ X} ↔ x ∈ X := by
        constructor
        · rintro ⟨p, hp, hpu⟩; rwa [← add_right_cancel hpu]
        · intro hx; exact ⟨x, hx, rfl⟩
      have hR : x + u ∈ {p + m • w | p ∈ A'} ↔ x ∈ {p + m • w | p ∈ A} := by
        rw [← hAu, ← hcomm A m]
        constructor
        · rintro ⟨p, hp, hpu⟩; rwa [← add_right_cancel hpu]
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [← hL, h1, hR]
  · intro X
    constructor
    · rintro ⟨A, hA, m, rfl⟩
      refine ⟨A, hA, m + 1, ?_⟩
      have := hshift_zsmul_w A m 1
      simpa [one_smul] using this.symm
    · rintro ⟨A, hA, m, hEq⟩
      refine ⟨A, hA, m - 1, ?_⟩
      ext x
      have h1 : x + w ∈ {p + w | p ∈ X} ↔ x + w ∈ {p + m • w | p ∈ A} := by rw [hEq]
      have hL : x + w ∈ {p + w | p ∈ X} ↔ x ∈ X := by
        constructor
        · rintro ⟨p, hp, hpw⟩; rwa [← add_right_cancel hpw]
        · intro hx; exact ⟨x, hx, rfl⟩
      have hR : x + w ∈ {p + m • w | p ∈ A} ↔ x ∈ {p + (m - 1) • w | p ∈ A} := by
        constructor
        · rintro ⟨p, hp, hpw⟩
          refine ⟨p, hp, ?_⟩
          have : p + (m - 1) • w + w = x + w := by
            rw [sub_smul, one_smul, ← hpw]; abel
          exact add_right_cancel this
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p, hp, ?_⟩
          rw [sub_smul, one_smul]
          abel
      rw [← hL, h1, hR]

end OneTile.FourKey
