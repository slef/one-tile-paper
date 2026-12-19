import QuarterTurns.Eigen
import QuarterTurns.Rotation

/-! Rotating T₀ translates its set of offsets. In particular its three
additional equations follow from the unrotated equation. -/
namespace QuarterTurns.Layers
open Function Position Rotation Orbit Lift
variable {G A B H G' A' B' H' : Type} [AddCommGroup G] [AddCommGroup G']

namespace Layer

def Stable (F : Layer G A B H) : Prop :=
  ∃ v, ∀ b, ∃ t, F.turn (F.offset b) = F.offset t + v

variable {F : Layer G A B H} {R : Layer G' A' B' H'}

theorem turn_prod (cop : F.m.Coprime R.m) (step : F.d.Coprime R.d) (z : G × G') :
    (F.prod R cop step).turn z = (F.turn z.1,R.turn z.2) := by
  obtain ⟨x,rfl⟩ := (F.prod R cop step).onto z
  rw [← commutes]
  exact Prod.ext (F.commutes x) (R.commutes x)

theorem Stable.prod (hf : F.Stable) (hr : R.Stable)
    (cop : F.m.Coprime R.m) (step : F.d.Coprime R.d) : (F.prod R cop step).Stable := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw⟩ := hr
  refine ⟨(v,w),?_⟩
  rintro ⟨a,b⟩
  obtain ⟨c,hc⟩ := hv a
  obtain ⟨d,hd⟩ := hw b
  refine ⟨(c,d),?_⟩
  rw [turn_prod]
  exact Prod.ext hc hd

theorem turn_add (x y : G) : F.turn (x+y) = F.turn x + F.turn y := by
  obtain ⟨x,rfl⟩ := F.onto x
  obtain ⟨y,rfl⟩ := F.onto y
  rw [← map_add,← F.commutes,← F.commutes,← F.commutes,← map_add]
  exact congrArg F.π (map_add lattice _ _)

theorem turn_zero (F : Layer G A B H) : F.turn 0 = 0 := by
  simpa using turn_sub F 0 0

theorem Stable.rotations [Nonempty A] [Fintype B] (hf : F.Stable)
    {S : Set G} (h : Exact S F.offset) :
    ∀ k, Exact S (fun b => spin F.turn k (F.offset b)) := by
  classical
  obtain ⟨v,hv⟩ := hf
  choose f ef using hv
  have inj : Injective f := by
    intro x y he
    have e : F.turn (F.offset x) = F.turn (F.offset y) := by rw [ef,ef,he]
    apply F.offset_injective
    rw [← turn_cycle F (F.offset x),← turn_cycle F (F.offset y),e]
  let e := Equiv.ofBijective f inj.bijective_of_finite
  have aux (k : Fin 4) (p : Exact S (fun b => spin F.turn k (F.offset b))) :
      Exact S (fun b => spin F.turn (k+1) (F.offset b)) := by
    intro z
    have q := p (z-spin F.turn k v)
    refine (e.existsUnique_congr ?_).mpr q
    intro b
    change z - spin F.turn (k+1) (F.offset b) ∈ S ↔
      z - spin F.turn k v - spin F.turn k (F.offset (f b)) ∈ S
    have eq : spin F.turn (k+1) (F.offset b) =
        spin F.turn k (F.offset (f b)) + spin F.turn k v := by
      rw [step (turn_cycle F)]
      have shift : F.turn (spin F.turn k (F.offset b)) = spin F.turn k (F.turn (F.offset b)) := by
        fin_cases k <;> rfl
      rw [shift,ef]
      fin_cases k <;> simp [spin,turn_add]
    rw [eq,add_comm,← sub_sub]
  intro k
  have h0 : Exact S (fun b => spin F.turn 0 (F.offset b)) := h
  have h1 := aux 0 h0
  have h2 := aux 1 h1
  have h3 := aux 2 h2
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Layer

variable {m L s : ℕ}

theorem ordinary_stable (h : s.Coprime m) (a : Sq m) : (ordinaryAt h a).Stable :=
  ⟨0,fun _ => ⟨(),by change (ordinaryAt h a).turn 0 = (0 : Sq m) + 0; simp [Layer.turn_zero]⟩⟩

def rot {m : ℕ} (a : Sq m) : Sq m := (-a.2,a.1)

theorem turn_formula {A B H : Type} (F : Layer (Sq m) A B H) (r : Sq m → Sq m)
    (compat : ∀ x, F.π (J x) = r (F.π x)) (z : Sq m) : F.turn z = r z := by
  obtain ⟨x,rfl⟩ := F.onto z
  rw [← F.commutes,compat]

variable [NeZero L]

theorem position_turn (q : Bool) (h : s.Coprime (L*L)) (a z : Sq (L*L)) :
    (positionAt q h a).turn z = rot z := by
  apply turn_formula
  intro x
  change axes q _ (rescale h (reduce _ (J x))) = rot (axes q _ (rescale h (reduce _ x)))
  cases q <;> simp [axes,rescale_eq,reduce_eq,J,rot]

theorem reversed (x : Digit L) : -lift x = lift (-1-x) + -lift (-1 : Digit L) := by
  have le : x.val ≤ (-1 : Digit L).val := by
    cases L with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ k => rw [ZMod.val_neg_one]; exact Nat.le_of_lt_succ (ZMod.val_lt x)
  rw [lift,lift,lift,ZMod.val_sub le,Nat.cast_sub le]
  abel

theorem position_stable (q : Bool) (h : s.Coprime (L*L)) (a : Sq (L*L)) :
    (positionAt q h a).Stable := by
  refine ⟨(-lift (-1 : Digit L),0),?_⟩
  rintro ⟨j,k⟩
  refine ⟨(-1-k,j),?_⟩
  rw [position_turn]
  exact Prod.ext (reversed k) (add_zero _).symm

theorem paired_stable : (paired L).Stable := by
  refine ⟨0,?_⟩
  rintro ⟨j,k⟩
  refine ⟨(k,-j),?_⟩
  rw [add_zero,turn_formula _ rot]
  · change (-high j,high k) = (high (-j),high k)
    rw [high_neg]
  · intro x
    change reduce _ (J x) = rot (reduce _ x)
    simp [J,rot,reduce_eq]

variable (D : Eigen.Data L)

theorem single_stable : D.single.Stable := by
  refine ⟨0,fun b => ⟨-D.i*b,?_⟩⟩
  rw [add_zero,turn_formula _ (fun z => (D.i*z.1,-D.i*z.2)) D.diagonal]
  exact Prod.ext (mul_zero _) rfl

theorem double_stable : D.double.Stable := by
  refine ⟨0,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨j,hj⟩ := Eigen.high_of_low (x := -D.raised.i * high a) (by simp)
  obtain ⟨k,hk⟩ := Eigen.high_of_low (x := D.raised.i * high b) (by simp)
  refine ⟨(j,k),?_⟩
  rw [add_zero,turn_formula _ (fun z => (D.raised.i*z.1,-D.raised.i*z.2)) D.raised.diagonal]
  exact Prod.ext hk hj

end QuarterTurns.Layers
