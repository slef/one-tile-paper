import QuarterTurns.RealGrid

/-! Recover the parent lattice placements in a common coordinate frame.
It suffices to use the keys forced at the grid sites. -/
namespace QuarterTurns.FourKey
open Set

theorem translate_comp (x u : Cell) (k : ℕ) :
    (frame 0 (scale x)).trans (frame k (scale u + adjust k)) =
      frame k (scale (u + turns k x) + adjust k) := by
  refine ((rigid_frame _ _).trans (rigid_frame _ _)).ext (rigid_frame _ _) fun p => ?_
  simp only [Homeomorph.trans_apply,frame_pt]
  change pt (_ + turns k (scale x + p)) = _
  rw [identity,rotate,add_assoc]

theorem unshift {x w : Cell} {k : ℕ} {g : Frame}
    (e : (frame 0 (scale x)).trans g = frame k (scale w + adjust k)) :
    g = frame k (scale (w-turns k x) + adjust k) := by
  have ee := translate_comp x (w-turns k x) k
  rw [sub_add_cancel,← e] at ee
  ext1 z
  obtain ⟨y,rfl⟩ := (frame 0 (scale x)).surjective z
  exact congrArg (fun h : Frame => h y) ee.symm

theorem frame_inj {k l : ℕ} {t u : Cell} (hk : k < 4) (hl : l < 4)
    (e : frame k (scale t + adjust k) = frame l (scale u + adjust l)) :
    (k,t) = (l,u) := by
  have aux (p : Cell) : scale t + adjust k + turns k p = scale u + adjust l + turns l p := by
    apply pt_inj
    rw [← frame_pt,← frame_pt,e]
  have zero (n : ℕ) : turns n 0 = 0 := by
    rcases n with _|_|_|n <;> simp [turns,J,Prod.ext_iff]
  have a := aux 0
  rw [zero,zero,add_zero,add_zero] at a
  have b := aux (1,0)
  rw [a] at b
  have c := add_left_cancel b
  have ke : k = l := by
    rcases k with _|_|_|k <;> rcases l with _|_|_|l <;>
      simp [turns,J,Prod.ext_iff] at c ⊢; omega
  subst l
  have tt := add_right_cancel a
  simp [scale,Prod.ext_iff] at tt ⊢
  omega

theorem Mosaic.same {ι : Type} {A : ι → Frame} (h : Mosaic A)
    {i j : ι} {w : Cell} (hi : landed (A i) w) (hj : landed (A j) w) : i = j := by
  apply h.separate
  rw [landed_image hi,landed_image hj,atKey,← Homeomorph.image_interior]
  have hp : pt (7,2) ∈ interior (solid tile) := pixel_inside wall.1 (by norm_num [pt])
  exact ⟨_,mem_image_of_mem _ (interior_subset hp),mem_image_of_mem _ hp⟩

theorem recover_dense {s : Shape} {P : Set Frame} (rig : ∀ f ∈ P, Rigid f)
    (h : Dense (good (replace s) P)) : Tiles s := by
  have hm := mosaic rig h
  obtain ⟨i,_⟩ := hm.fill univ isOpen_univ univ_nonempty
  let f := (part i).symm
  let A (j : Parts s P) := (part j).trans f
  have H : Mosaic A := hm.move (hm.rigid i).symm
  have init : A i = Homeomorph.refl Plane := Homeomorph.ext fun z => (part i).symm_apply_apply z
  let Q : Set (ℕ × Cell) :=
    {p | ∃ g : P, g.val.trans f = frame p.1 (scale p.2 + adjust p.1)}
  refine ⟨Q,fun w => ?_⟩
  obtain ⟨⟨g,⟨x,hx⟩⟩,k,hk,eq⟩ := H.grid i init w
  have eg : g.val.trans f = frame k (scale (w-turns k x) + adjust k) :=
    unshift (x := x) eq
  refine ⟨(k,w-turns k x),⟨⟨g,eg⟩,hk,x,hx,sub_add_cancel _ _⟩,?_⟩
  rintro ⟨l,u⟩ ⟨⟨b,eb⟩,hl,y,hy,ey⟩
  change b.val.trans f = frame l (scale u + adjust l) at eb
  change u + turns l y = w at ey
  have hb : landed (A (b,⟨y,hy⟩)) w := by
    refine ⟨l,hl,?_⟩
    change (frame 0 (scale y)).trans (b.val.trans f) = _
    rw [eb,translate_comp,ey]
  have hh : (b,⟨y,hy⟩) = ((g,⟨x,hx⟩) : Parts s P) := H.same hb ⟨k,hk,eq⟩
  have be := (Prod.mk.inj hh).1
  subst b
  exact frame_inj hl hk (eb.symm.trans eg)

end QuarterTurns.FourKey
