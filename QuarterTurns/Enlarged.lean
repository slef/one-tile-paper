import QuarterTurns.ScaleLayer

/-! Combine the background and ordinary CRT layers, reordering the
coordinates to put the inputs first. -/
namespace QuarterTurns.Layers.Layer
open Function
variable {G A B H G' B' : Type} [AddCommGroup G] [AddCommGroup G']
    (L : Layer G A B H) (e : G ≃+ G') (f : B' ≃ B)

def shuffle : Layer G' A B' H where
  m := L.m
  d := L.d
  pos := L.pos
  π := e.toAddMonoidHom.comp L.π
  onto := e.surjective.comp L.onto
  same := fun x y => e.injective.eq_iff.trans (L.same x y)
  label := L.label ∘ e.symm
  coset := by simpa [comp_def] using L.coset
  target := e ∘ L.target
  offset := e ∘ L.offset ∘ f
  transversal := by
    simp only [comp_apply,← map_sub,AddEquiv.symm_apply_apply]
    exact L.transversal.comp ((Equiv.refl A).prodCongr f).bijective

theorem shuffle_turn (z : G') :
    (L.shuffle e f).turn z = e (L.turn (e.symm z)) := by
  obtain ⟨x,rfl⟩ := (L.shuffle e f).onto z
  rw [← commutes]
  change e (L.π (J x)) = e (L.turn (e.symm (e (L.π x))))
  rw [e.symm_apply_apply,L.commutes]

end QuarterTurns.Layers.Layer

namespace QuarterTurns.Bundle
open Function Layers Channel Lift
variable {ι W D A B H : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) [Fintype ι] [∀ i, Fintype (J i)]
    (L : Layer (W × D) A (B × D) H)
    (diff : Distinct F) (fresh : L.m.Coprime (modulus F))

def enlarged : Layer (Ambient F W D) (A × Ports F) (B × Outputs F D)
    (H × Ports F × Ports F) :=
  ((L.scaled fresh.symm).prod (layer F diff) fresh
    (Nat.Coprime.of_dvd_left L.multiple fresh)).shuffle
      (AddEquiv.prodProdProdComm W D _ _) (Equiv.prodAssoc B D (Ports F)).symm

theorem enlarged_offset {w : B → W} (off : L.offset = offsets w 0) :
    (enlarged F L diff fresh).offset = offsets (window F w) 0 := by
  funext x
  rcases x with ⟨b,d,p⟩
  simp [enlarged,Layer.shuffle,Layer.prod,Layer.scaled,layer,off,offsets,window]

theorem port_turn (p : Ports F × Ports F) :
    (layer F diff).turn p =
      (AddEquiv.piCongrRight (fun i => (F i).input) p.1,
       AddEquiv.piCongrRight (fun i => (F i).outputTurn) p.2) := by
  obtain ⟨x,rfl⟩ := (layer F diff).onto p
  rw [← Layer.commutes]
  exact diagonal F x

theorem enlarged_turn {s : W ≃+ W} {t : D ≃+ D} (bg : L.turn = Prod.map s t) :
    (enlarged F L diff fresh).turn = Prod.map (σ F s) (τ F t) := by
  funext z
  rw [enlarged,Layer.shuffle_turn]
  erw [Layer.turn_prod (F := L.scaled fresh.symm) (R := layer F diff)]
  rw [L.scaled_turn,port_turn,bg]
  rfl

theorem enlarged_target {pos : A → Cell → W}
    (loc : ∀ a x, L.target a + L.π ((L.d : ℤ) • x) = (pos a x,0))
    (a : A) (p : Ports F) (x : Cell) :
    let M := enlarged F L diff fresh
    M.target (a,p) + M.π ((M.d : ℤ) • x) = ((pos a x,p),0) := by
  let R := layer F diff
  let y := ((L.d * modulus F : ℕ) : ℤ) • x
  have a1 : L.target a + (L.scaled fresh.symm).π y = (pos a x,0) := by
    unfold y
    rw [Nat.cast_mul,mul_comm,mul_smul,L.scaled_step,loc]
  have a2 : R.π y = 0 := by
    change R.π (((L.d * R.m : ℕ) : ℤ) • x) = 0
    rw [Nat.cast_mul,mul_comm,mul_smul,map_zsmul,R.zero_mul]
  let e := AddEquiv.prodProdProdComm W D (Ports F) (Ports F)
  change e (L.target a,(p,0)) + e ((L.scaled fresh.symm).π y,R.π y) = _
  rw [← map_add,Prod.mk_add_mk,a1,a2,add_zero]
  rfl

end QuarterTurns.Bundle
