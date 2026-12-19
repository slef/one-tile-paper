import QuarterTurns.Layers

/-! The four kinds of square factors used for T₀. -/
namespace QuarterTurns.Layers
open Function Square Position

abbrev Sq (m : ℕ) := ZMod m × ZMod m

def reduce (m : ℕ) : Cell →+ Sq m :=
  ((Int.castAddHom _).comp (AddMonoidHom.fst _ _)).prod
    ((Int.castAddHom _).comp (AddMonoidHom.snd _ _))

theorem reduce_eq (m : ℕ) (x : Cell) : reduce m x = ((x.1 : ZMod m),(x.2 : ZMod m)) := rfl

theorem onto (m : ℕ) : Surjective (reduce m) := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
  exact ⟨(x,y),rfl⟩

theorem modulo (m : ℕ) (x y : Cell) :
    reduce m x = reduce m y ↔ Aligned m x y := by
  simp only [reduce_eq,Prod.mk.injEq,ZMod.intCast_eq_intCast_iff,aligned_iff]

def ordinary {m : ℕ} (a : Sq m) : Layer (Sq m) Unit Unit Unit where
  m := m
  d := 1
  pos := Nat.zero_lt_one
  π := reduce m
  onto := onto m
  same := modulo m
  label := fun _ => ()
  coset := fun x y => by
    rw [aligned_iff,Nat.cast_one]
    exact iff_of_true rfl ⟨Int.modEq_one,Int.modEq_one⟩
  target := fun _ => a
  offset := fun _ => 0
  transversal := ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨((),()),rfl⟩⟩

def auxiliary (m : ℕ) [NeZero m] : Layer (Sq m) (ZMod m) (ZMod m) (Sq m) where
  m := m
  d := m
  pos := NeZero.pos _
  π := reduce m
  onto := onto m
  same := modulo m
  label := id
  coset := modulo m
  target := fun x => (x,0)
  offset := fun y => (0,y)
  transversal := by
    simpa [Bijective,Injective,Surjective,Prod.map] using
      (Equiv.prodCongr (Equiv.refl (ZMod m)) (Equiv.neg (ZMod m))).bijective

variable {L : ℕ} [NeZero L]

def lows (L : ℕ) := Prod.map (low L) (low L)

omit [NeZero L] in
theorem low_reduce (x : Cell) : lows L (reduce (L*L) x) = reduce L x := by
  simp [lows,reduce_eq]

def position (a : Sq (L*L)) : Layer (Sq (L*L)) Unit (Sq L) (Sq L) where
  m := L*L
  d := L
  pos := NeZero.pos _
  π := reduce (L*L)
  onto := onto _
  same := modulo _
  label := lows L
  coset := fun x y => by rw [low_reduce,low_reduce,modulo]
  target := fun _ => a
  offset := Prod.map lift lift
  transversal := by
    have e : (fun p : Unit × Sq L => lows L (a - Prod.map lift lift p.2)) =
        (Equiv.subLeft (lows L a)) ∘ (Equiv.punitProd (Sq L)) := by
      funext p
      ext <;> simp [lows]
    rw [e]
    exact (Equiv.subLeft _).bijective.comp (Equiv.punitProd _).bijective

/-- Each output lies above the other input. -/
def paired (L : ℕ) [NeZero L] : Layer (Sq (L*L)) (Sq L) (Sq L) (Sq (L*L)) where
  m := L*L
  d := L*L
  pos := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  π := reduce (L*L)
  onto := onto _
  same := modulo _
  label := id
  coset := modulo _
  target := Prod.map lift lift
  offset := fun p => (high p.2, high p.1)
  transversal := by
    have one : Bijective (fun p : Digit L × Digit L => lift p.1 - high p.2) := by
      let f := (Equiv.prodComm (Digit L) (Digit L)).trans
        (Equiv.prodCongr (Equiv.neg _) (Equiv.refl _))
      have e : (fun p : Digit L × Digit L => lift p.1 - high p.2) =
          (fun p : Digit L × Digit L => high p.1 + lift p.2) ∘ f := by
        funext p
        simp [f,sub_eq_add_neg,add_comm]
      rw [e]
      exact Window.digits.comp f.bijective
    exact (one.prodMap one).comp ((Equiv.prodProdProdComm _ _ _ _).bijective.comp
      (Equiv.prodCongr (Equiv.refl (Sq L)) (Equiv.prodComm _ _)).bijective)

namespace Layer
variable {G A B H : Type} [AddCommGroup G] (F : Layer G A B H)

noncomputable def turn (g : G) : G := F.π (J ((F.onto g).choose))

theorem commutes (x : Cell) : F.π (J x) = F.turn (F.π x) := by
  have e := (F.same _ _).mp (F.onto (F.π x)).choose_spec.symm
  obtain ⟨u,hu⟩ := (aligned_iff _ _ _).mp e
  exact (F.same _ _).mpr ((aligned_iff _ _ _).mpr ⟨hu.neg,u⟩)

end Layer

variable {m s : ℕ}

def divide (h : s.Coprime m) : ZMod m ≃+ ZMod m where
  toFun := fun x => ↑(ZMod.unitOfCoprime s h)⁻¹ * x
  invFun := fun x => ↑(ZMod.unitOfCoprime s h) * x
  left_inv := fun _ => Units.mul_inv_cancel_left _ _
  right_inv := fun _ => Units.inv_mul_cancel_left _ _
  map_add' := fun _ _ => mul_add _ _ _

theorem undo (h : s.Coprime m) (x : ZMod m) :
    divide h ((s : ZMod m) * x) = x := by
  rw [← ZMod.coe_unitOfCoprime s h]
  exact (divide h).apply_symm_apply x

def rescale (h : s.Coprime m) : Sq m ≃+ Sq m := (divide h).prodCongr (divide h)

theorem rescale_eq (h : s.Coprime m) (x : Sq m) :
    rescale h x = (divide h x.1,divide h x.2) := rfl

theorem rescale_step (h : s.Coprime m) (x : Cell) :
    rescale h (reduce m ((s : ℤ) • x)) = reduce m x := by
  ext <;> simp [rescale_eq,reduce_eq,undo]

omit [NeZero L] in
theorem preserve_low (h : s.Coprime (L*L)) (x y : Coord L) :
    low L (divide h x) = low L (divide h y) ↔ low L x = low L y := by
  constructor
  · intro e
    have inverse (a : Coord L) : ↑(ZMod.unitOfCoprime s h) * divide h a = a :=
      (divide h).symm_apply_apply _
    calc
      _ = low L (↑(ZMod.unitOfCoprime s h) * divide h x) := congrArg _ (inverse _).symm
      _ = _ := by rw [map_mul,e,← map_mul,inverse]
  · intro e
    change low L (↑(ZMod.unitOfCoprime s h)⁻¹ * x) =
      low L (↑(ZMod.unitOfCoprime s h)⁻¹ * y)
    rw [map_mul,map_mul,e]

def ordinaryAt (h : s.Coprime m) (a : Sq m) :=
  (ordinary a).rebase (rescale h) (fun _ _ => Iff.rfl)

theorem ordinary_step (h : s.Coprime m) (a : Sq m) (x : Cell) :
    (ordinaryAt h a).π ((s : ℤ) • x) = reduce m x := rescale_step h x

def axes (q : Bool) (m : ℕ) : Sq m ≃+ Sq m :=
  if q then
    { toFun := fun x => (x.2,-x.1)
      invFun := fun x => (-x.2,x.1)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := fun _ _ => by simp [add_comm] }
  else AddEquiv.refl _

def positionAt (q : Bool) (h : s.Coprime (L*L)) (a : Sq (L*L)) :=
  (position a).rebase ((rescale h).trans (axes q _)) (by
    intro x y
    change lows L (axes q _ (rescale h x)) = lows L (axes q _ (rescale h y)) ↔ lows L x = lows L y
    cases q <;> simp [axes,rescale_eq,lows,Prod.ext_iff,preserve_low,and_comm])

theorem scaled_digit (x : ℤ) :
    ((L : Coord L) * (x : Coord L)) = high (x : ZMod L) := by
  have h : ((x : ZMod L).val : Coord L) * L = (x : Coord L) * L := by
    rw [← Int.cast_natCast,← Int.cast_natCast L,← Int.cast_mul,← Int.cast_mul,
      ZMod.intCast_eq_intCast_iff,Nat.cast_mul]
    have eq : ((x : ZMod L).val : ℤ) ≡ x [ZMOD (L : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    exact Int.ModEq.mul_right' eq
  rw [high,Nat.cast_mul,mul_comm,← h,mul_comm]

theorem position_step (q : Bool) (h : s.Coprime (L*L)) (a : Sq (L*L)) (x : Cell) :
    (positionAt q h a).π (((s*L : ℕ) : ℤ) • x) =
      axes q _ (Prod.map high high (reduce L x)) := by
  change axes q _ (rescale h (reduce _ _)) = _
  rw [Nat.cast_mul,mul_smul,rescale_step]
  congr 1
  simp [reduce_eq,scaled_digit]

theorem aux_step {A B : Type} (F : Layer (Sq m) A B (Sq m)) (h : F.π = reduce m)
    (x : Cell) : F.π (((s*m : ℕ) : ℤ) • x) = 0 := by
  rw [h]
  simp [reduce_eq]

end QuarterTurns.Layers
