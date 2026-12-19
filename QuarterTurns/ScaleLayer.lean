import QuarterTurns.BundleLayer

/-! Scale a background quotient by the inverse of the new bar
spacing multiplier. This keeps every old bar plane unchanged. -/
namespace QuarterTurns.Layers.Layer
open Function Square
variable {G A B H : Type} [AddCommGroup G] (L : Layer G A B H)

theorem multiple : L.d ∣ L.m := by
  have eq : L.π ((L.m : ℤ),0) = L.π 0 :=
    (L.same _ _).mpr ⟨(1,0),by simp⟩
  have h := (L.coset _ _).mp (congrArg L.label eq)
  have f := (aligned_iff _ _ _).mp h
  have he : (L.d : ℤ) ∣ (L.m : ℤ) := by
    simpa using Int.modEq_iff_dvd.mp f.1.symm
  exact_mod_cast he

theorem zero_mul (z : G) : (L.m : ℤ) • z = 0 := by
  obtain ⟨x,rfl⟩ := L.onto z
  rw [← map_zsmul,← map_zero L.π]
  exact (L.same _ _).mpr ⟨x,by simp⟩

variable {n : ℕ} (h : n.Coprime L.m)
include h

theorem cancel_mul (z : G) :
    n.gcdA L.m • ((n : ℤ) • z) = z := by
  have e := Nat.gcd_eq_gcd_ab n L.m
  rw [h.gcd_eq_one,Nat.cast_one] at e
  have he := congrArg (fun k : ℤ => k • z) e
  simp only [one_smul,add_smul,mul_comm (L.m : ℤ),mul_comm (n : ℤ),mul_smul,
    L.zero_mul,smul_zero,add_zero] at he
  exact he.symm

omit h in
theorem aligned_smul {x y : Cell} {d : ℤ} (k : ℤ) (e : Aligned d x y) :
    Aligned d (k • x) (k • y) := by
  obtain ⟨u,rfl⟩ := e
  exact ⟨k • u,by rw [smul_add,smul_comm k d]⟩

def scaled (h : n.Coprime L.m) : Layer G A B H where
  m := L.m
  d := L.d
  pos := L.pos
  π := n.gcdA L.m • L.π
  onto := by
    intro z
    obtain ⟨x,hx⟩ := L.onto ((n : ℤ) • z)
    exact ⟨x,by rw [AddMonoidHom.smul_apply,hx,L.cancel_mul h]⟩
  same := by
    intro x y
    simp only [AddMonoidHom.smul_apply]
    refine Iff.trans ⟨fun e => ?_,fun e => congrArg (n.gcdA L.m • ·) e⟩ (L.same x y)
    rw [← L.cancel_mul h (L.π x),← L.cancel_mul h (L.π y),smul_comm,smul_comm _ (n : ℤ),e]
  label := L.label
  coset := by
    intro x y
    simp only [AddMonoidHom.smul_apply,← map_zsmul,L.coset]
    refine ⟨fun e => ?_,aligned_smul _⟩
    have he := (L.coset _ _).mpr (aligned_smul (n : ℤ) e)
    rw [smul_comm (n : ℤ),smul_comm (n : ℤ) _ y] at he
    simp only [map_zsmul,L.cancel_mul h] at he
    exact (L.coset _ _).mp he
  target := L.target
  offset := L.offset
  transversal := L.transversal

theorem scaled_step (x : Cell) :
    (L.scaled h).π ((n : ℤ) • x) = L.π x := by
  change n.gcdA L.m • L.π _ = _
  rw [map_zsmul,L.cancel_mul h]

theorem scaled_turn (z : G) : (L.scaled h).turn z = L.turn z := by
  obtain ⟨x,rfl⟩ := L.onto z
  conv_lhs => rw [← L.scaled_step h x,← commutes]
  rw [show J ((n : ℤ) • x) = (n : ℤ) • J x from map_zsmul Rotation.lattice _ _,
    L.scaled_step h,L.commutes]

end QuarterTurns.Layers.Layer
