import QuarterTurns.Mosaic
import Mathlib.Tactic.FinCases

/-! Propagating the local neck obstruction through arbitrary real frames. -/
namespace QuarterTurns.FourKey
open Set

theorem Rigid.affine {f : Frame} (hf : Rigid f) (z : Plane) :
    f z = f (pt 0) + z.1 • (f (pt (1,0)) - f (pt 0)) +
      z.2 • (f (pt (0,1)) - f (pt 0)) := by
  obtain ⟨M,rfl⟩ := hf
  change M.act _ = M.act _ + _ • (M.act _ - M.act _) + _ • (M.act _ - M.act _)
  simp [Motion.act,pt,Prod.ext_iff]
  constructor <;> ring

theorem Rigid.ext {f g : Frame} (hf : Rigid f) (hg : Rigid g)
    (e : ∀ p : Cell, f (pt p) = g (pt p)) : f = g := by
  ext1 z
  rw [hf.affine z,hg.affine z,e,e,e]

def landed (f : Frame) (w : Cell) :=
  ∃ k : ℕ, k < 4 ∧ f = frame k (scale w + adjust k)

theorem landed_image {f : Frame} {w : Cell} (h : landed f w) :
    f '' solid tile = atKey w := by
  obtain ⟨k,_,rfl⟩ := h
  exact orient w k

theorem spin_comp (j k : Fin 4) (p : Cell) :
    rotate j.val (rotate k.val p) = rotate (j+k).val p := by
  fin_cases j <;> fin_cases k <;> simp [rotate,adjust,turns,J,Prod.ext_iff]

variable {ι : Type} {A : ι → Frame}

theorem Mosaic.below (h : Mosaic A) (i : ι) (hi : A i '' solid tile = solid tile) :
    ∃ j, landed (A j) (0,-1) := by
  have op : IsOpen neck :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  obtain ⟨j,z,hz,e⟩ := h.fill neck op ⟨(8,2),by norm_num [neck]⟩
  have ne : j ≠ i := by
    rintro rfl
    rw [hi] at hz
    exact disjoint_left.mp neck_empty e hz
  have avoid : Disjoint (A j '' solid tile) (interior (solid tile)) := by
    nth_rw 2 [← hi]
    rw [disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp (fun hh => ne (h.separate _ _ hh))
  obtain ⟨M,eq⟩ := h.rigid j
  rw [eq,M.image] at avoid hz
  obtain ⟨_,k,hk,step⟩ := M.local_forcing avoid ⟨z,hz,e⟩
  refine ⟨j,k,hk,(h.rigid j).ext (rigid_frame _ _) fun p => ?_⟩
  rw [eq,frame_pt,add_assoc]
  change (M.X p, M.Y p) = pt (scale (0,-1) + rotate k p)
  simp [pt,scale,(step p).1,(step p).2]

theorem Mosaic.advance (h : Mosaic A) {i : ι} {w : Cell} (hi : landed (A i) w)
    (j : Fin 4) : ∃ l, landed (A l) (w + turns j.val (0,-1)) := by
  let f := frame j.val (scale w + adjust j.val)
  have hf : Rigid f := rigid_frame _ _
  have aux : (A i |>.trans f.symm) '' solid tile = solid tile := by
    rw [trans_image,landed_image hi,← orient w j.val]
    change f.symm '' (f '' solid tile) = _
    simp [image_image]
  obtain ⟨l,k,hk,eq⟩ := (h.move hf.symm).below i aux
  let m := j + (⟨k,hk⟩ : Fin 4)
  refine ⟨l,m.val,m.isLt,(h.rigid l).ext (rigid_frame _ _) fun p => ?_⟩
  have e := congrArg (fun g : Frame => f (g (pt p))) eq
  simp only [Homeomorph.trans_apply,Homeomorph.apply_symm_apply,frame_pt] at e
  rw [e,frame_pt]
  rw [frame_pt,add_assoc (scale (0,-1))]
  change pt (_ + turns j.val (scale (0,-1) + rotate k p)) = _
  rw [identity,spin_comp j ⟨k,hk⟩,add_assoc]
  rfl

theorem Mosaic.grid (h : Mosaic A) (i : ι) (hi : A i = Homeomorph.refl Plane) :
    ∀ w, ∃ l, landed (A l) w := by
  let G (w : Cell) := ∃ l, landed (A l) w
  have zero : G (0,0) := by
    refine ⟨i,0,by decide,(h.rigid i).ext (rigid_frame _ _) fun p => ?_⟩
    rw [hi,frame_pt]
    simp [scale,adjust,turns,pt]
  have next {w : Cell} (j : Fin 4) (hw : G w) : G (w + turns j.val (0,-1)) := by
    obtain ⟨l,hl⟩ := hw
    exact h.advance hl j
  have line (x : ℤ) : G (x,0) := by
    induction x using Int.induction_on with
    | zero => exact zero
    | succ i ih => simpa [turns,J] using next 1 ih
    | pred i ih => simpa [turns,J,sub_eq_add_neg] using next 3 ih
  rintro ⟨x,y⟩
  induction y using Int.induction_on with
  | zero => exact line x
  | succ i ih => simpa [turns,J] using next 2 ih
  | pred i ih => simpa [turns,sub_eq_add_neg] using next 0 ih

end QuarterTurns.FourKey
