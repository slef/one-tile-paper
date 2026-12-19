import QuarterTurns.PixelFrame

/-! Splitting a dense exact cover into keys. Overlap on closed pixel
boundaries is allowed. -/
namespace QuarterTurns.FourKey
open Set

def core : Set Plane := {z | ∃ p ∈ tile, |z.1-p.1| < 1/2 ∧ |z.2-p.2| < 1/2}

theorem core_open : IsOpen core := by
  simp only [core,ofPred_exists,ofPred_and]
  apply isOpen_iUnion
  intro p
  apply IsOpen.inter
  · by_cases hp : p ∈ tile <;> simp [hp]
  exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)

theorem core_sub : core ⊆ solid tile := by
  rintro z ⟨p,hp,h⟩
  exact interior_subset (pixel_inside hp h)

theorem regular : solid tile ⊆ closure core := by
  rintro z ⟨p,hp,hx,hy⟩
  let I (a : ℤ) := Ioo ((a : ℝ)-1/2) (a+1/2)
  have hc (a : ℤ) : closure (I a) = Icc ((a : ℝ)-1/2) (a+1/2) :=
    closure_Ioo (by linarith)
  have sub : I p.1 ×ˢ I p.2 ⊆ core := by
    rintro w ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨p,hp,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  apply closure_mono sub
  rw [closure_prod_eq,hc,hc]
  rw [abs_le] at hx hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem key_unique {w u : Cell} {z : Plane}
    (h : z ∈ frame 0 (scale w) '' core) (e : z ∈ atKey u) : w = u := by
  obtain ⟨y,⟨p,hp,a,b⟩,rfl⟩ := h
  obtain ⟨q,hq,eq⟩ := (frame_solid 0 _ tile _).mp e
  have he : scale w + p = scale u + q := by
    apply near_unique _ eq
    simpa [frame_formula] using And.intro a b
  exact ((fundamental _ _).mp ⟨p,hp,he⟩).trans ((fundamental _ _).mp ⟨q,hq,rfl⟩).symm

variable {ι : Type}

structure Mosaic (A : ι → Frame) : Prop where
  rigid : ∀ i, Rigid (A i)
  fill : ∀ U : Set Plane, IsOpen U → U.Nonempty → ∃ i, (A i '' solid tile ∩ U).Nonempty
  separate : ∀ i j, (A i '' solid tile ∩ interior (A j '' solid tile)).Nonempty → i = j

theorem trans_image (f g : Frame) (s : Set Plane) :
    (f.trans g) '' s = g '' (f '' s) := (image_image g f s).symm

theorem Mosaic.move {A : ι → Frame} (h : Mosaic A) {f : Frame} (hf : Rigid f) :
    Mosaic (fun i => (A i).trans f) where
  rigid i := (h.rigid i).trans hf
  fill U op ne := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨i,x,hx,e⟩ := h.fill (f ⁻¹' U) (op.preimage f.continuous)
      ⟨f.symm z,by simpa using hz⟩
    exact ⟨i, f x, by rw [trans_image]; exact mem_image_of_mem f hx,e⟩
  separate i j := by
    rw [trans_image,trans_image,← f.image_interior]
    rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    exact h.separate i j ⟨z,hz,by simpa [f.image_eq_preimage_symm] using he⟩

def good (s : Shape) (P : Set Frame) : Set Plane := {z | ∃! f, f ∈ P ∧ z ∈ f '' solid s}

abbrev Parts (s : Shape) (P : Set Frame) := P × {x : Cell // x ∈ s}

def part {s : Shape} {P : Set Frame} (i : Parts s P) : Frame :=
  (frame 0 (scale i.2.val)).trans i.1.val

theorem part_sub {s : Shape} {P : Set Frame} (i : Parts s P) :
    part i '' solid tile ⊆ i.1.val '' solid (replace s) := by
  rw [part,trans_image]
  exact image_mono (fun z hz => (split_solid s z).mpr ⟨_,i.2.property,hz⟩)

theorem mosaic {s : Shape} {P : Set Frame} (rig : ∀ f ∈ P, Rigid f)
    (h : Dense (good (replace s) P)) : Mosaic (part (s := s) (P := P)) where
  rigid i := (rigid_frame _ _).trans (rig _ i.1.property)
  fill U op ne := by
    obtain ⟨z,hz,f,⟨hf,y,hy,rfl⟩,_⟩ := h.inter_open_nonempty U op ne
    obtain ⟨x,hx,e⟩ := (split_solid _ _).mp hy
    refine ⟨(⟨f,hf⟩,⟨x,hx⟩),f y,?_,hz⟩
    rw [part,trans_image]
    exact mem_image_of_mem _ e
  separate i j := by
    rintro ⟨z,⟨x,hx,rfl⟩,hz⟩
    have hc : part i x ∈ closure (part i '' core) := by
      rw [← (part i).image_closure]
      exact mem_image_of_mem _ (regular hx)
    obtain ⟨y,hy⟩ := (mem_closure_iff.mp hc _ isOpen_interior hz)
    obtain ⟨w,⟨hw,he⟩,hu⟩ := h.inter_open_nonempty _
      (isOpen_interior.inter ((part i).isOpenMap _ core_open)) ⟨y,hy⟩
    have hi := part_sub i (image_mono core_sub he)
    have hj := part_sub j (interior_subset hw)
    have eq := ExistsUnique.unique hu ⟨i.1.property,hi⟩ ⟨j.1.property,hj⟩
    rcases i with ⟨⟨f,hf⟩,⟨a,ha⟩⟩
    rcases j with ⟨⟨g,hg⟩,⟨b,hb⟩⟩
    change f = g at eq
    subst g
    have hw' := interior_subset hw
    simp only [part,trans_image,f.image_eq_preimage_symm,mem_preimage] at he hw'
    have e : a = b := key_unique he hw'
    subst b
    rfl

end QuarterTurns.FourKey
