import QuarterTurns.CoreLayer

/-! Split the independent eigenbasis squares into inputs and outputs,
then add them to a window layer in the format expected by the compiler. -/
namespace QuarterTurns.Background
open Function Layers Channel
variable {I : Type} (m : I → ℕ) (e : ∀ i, Eigen.Data (m i))

abbrev Digits := ∀ i, ZMod (m i)

def pack : (∀ i, Sq (m i)) ≃+ Digits m × Digits m where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def input := AddEquiv.piCongrRight (fun i => (RotatedClock.unit (e i)).symm)
def output := AddEquiv.piCongrRight (fun i => RotatedClock.unit (e i))

variable [Fintype I] [∀ i, NeZero (m i)]
    (cop : Pairwise (fun i j => (m i).Coprime (m j)))

def clocks : Layer (Digits m × Digits m) (Digits m) (Digits m) (∀ i, Sq (m i)) :=
  (Layer.auxiliaries (fun i => (e i).single) cop (fun _ => rfl)).shuffle
    (pack m) (Equiv.refl _)

theorem clocks_turn (x : Digits m × Digits m) :
    (clocks m e cop).turn x = (input m e x.1,output m e x.2) := by
  rw [clocks,Layer.shuffle_turn]
  apply (pack m).symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext i
  erw [Layer.aux_turn,RotatedClock.one_turn]
  rfl

variable {W A B H : Type} [AddCommGroup W] (L : Layer W A B H)
    (fresh : L.m.Coprime (∏ i, m i))

def extend : Layer ((W × Digits m) × Digits m) (A × Digits m) (B × Digits m)
    (H × (∀ i, Sq (m i))) :=
  (L.join (clocks m e cop) fresh).shuffle
    AddEquiv.prodAssoc.symm (Equiv.refl _)

def window (b : B) : W × Digits m := (L.offset b,0)

theorem offsets_eq : (extend m e cop L fresh).offset = offsets (window m L) 0 := by
  funext b
  simp only [offsets,Pi.zero_apply,add_zero]
  rfl

noncomputable def spin (L : Layer W A B H) := L.spinEquiv.prodCongr (input m e)

theorem rotation : (extend m e cop L fresh).turn = Prod.map (spin m e L) (output m e) := by
  funext z
  rw [extend,Layer.shuffle_turn]
  erw [Layer.join_turn,clocks_turn]
  rfl

def location (a : A × Digits m) (z : Cell) :=
  (L.target a.1 + L.π ((L.d : ℤ) • z),a.2)

theorem target (a : A × Digits m) (z : Cell) :
    let M := extend m e cop L fresh
    M.target a + M.π ((M.d : ℤ) • z) = (location m L a z,0) := by
  let R := clocks m e cop
  let f : W × Digits m × Digits m ≃+ (W × Digits m) × Digits m := AddEquiv.prodAssoc.symm
  have zero : R.π ((R.d : ℤ) • z) = 0 := by
    rw [map_zsmul]
    exact R.zero_mul _
  change f (L.target a.1,(a.2,0)) +
    f ((L.join R fresh).π (((L.join R fresh).d : ℤ) • z)) = _
  erw [Layer.join_step,zero,← map_add,Prod.mk_add_mk,add_zero]
  rfl

theorem stable (h : L.Stable) : (extend m e cop L fresh).Stable := by
  obtain ⟨v,hv⟩ := h
  refine ⟨((v,0),0),?_⟩
  rintro ⟨b,d⟩
  obtain ⟨c,hc⟩ := hv b
  refine ⟨(c,output m e d),?_⟩
  rw [rotation,offsets_eq]
  simp only [offsets,Pi.zero_apply,add_zero,window,Prod.map_apply,spin,
    Prod.mk_add_mk]
  exact Prod.ext (Prod.ext hc (map_zero (input m e))) rfl

end QuarterTurns.Background
