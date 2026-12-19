import QuarterTurns.NeckHost
import Mathlib.Tactic.LinearCombination

/-! Coordinate changes by real orthogonal motions. -/
namespace QuarterTurns.FourKey
abbrev Plane := ℝ × ℝ
abbrev Frame := Plane ≃ₜ Plane
def pt (p : Cell) : Plane := (p.1,p.2)
theorem pt_inj : Function.Injective pt := by
  intro p q eq
  simpa [pt,Prod.ext_iff] using eq

namespace Motion
variable (M N : Motion)

def act (z : Plane) : Plane :=
  (M.a + M.d * (M.c*z.1-M.s*z.2), M.b + M.s*z.1+M.c*z.2)

def inv : Motion where
  a := -(M.d*M.c*M.a + M.s*M.b)
  b := M.d*M.s*M.a - M.c*M.b
  c := M.c
  s := -M.d*M.s
  d := M.d
  sign := M.sign
  norm := by rcases M.sign with h|h <;> simpa [h] using M.norm

theorem undo (z : Plane) : M.inv.act (M.act z) = z := by
  rcases M.sign with h|h <;> simp [inv,act,h,Prod.ext_iff] <;> constructor
  all_goals first | linear_combination z.1 * M.norm | linear_combination z.2 * M.norm

theorem redo (z : Plane) : M.act (M.inv.act z) = z := by
  rcases M.sign with h|h <;> simp [inv,act,h,Prod.ext_iff] <;> constructor
  all_goals first | linear_combination (z.1-M.a) * M.norm | linear_combination (z.2-M.b) * M.norm

def home : Frame where
  toFun := M.act
  invFun := M.inv.act
  left_inv := M.undo
  right_inv := M.redo
  continuous_toFun := by unfold act; fun_prop
  continuous_invFun := by unfold act; fun_prop

def comp : Motion where
  a := (M.act (N.a,N.b)).1
  b := (M.act (N.a,N.b)).2
  c := M.c*N.c - M.s*N.d*N.s
  s := M.s*N.d*N.c + M.c*N.s
  d := M.d*N.d
  sign := by rcases M.sign with h|h <;> rcases N.sign with e|e <;> simp [h,e]
  norm := by
    rcases N.sign with e|e <;> simp [e] <;>
      linear_combination (N.c^2+N.s^2) * M.norm + N.norm

theorem comp_act (z : Plane) : (M.comp N).act z = M.act (N.act z) := by
  rcases N.sign with e|e <;> simp [act,comp,e,Prod.ext_iff] <;> constructor <;> ring

theorem image : M.home '' solid tile = M.placed := by
  ext z
  constructor
  · rintro ⟨z,⟨p,hp,u,v⟩,rfl⟩
    refine ⟨p,hp,_,_,u,v,?_⟩
    change M.act z = _
    simp [act,X,Y,Prod.ext_iff]
    constructor <;> ring
  · rintro ⟨p,hp,u,v,hu,hv,rfl⟩
    refine ⟨(p.1+u,p.2+v),⟨p,hp,by simpa using hu,by simpa using hv⟩,?_⟩
    change M.act _ = _
    simp [act,X,Y,Prod.ext_iff]
    constructor <;> ring

end Motion

def Rigid (f : Frame) := ∃ M : Motion, f = M.home

theorem Rigid.symm {f : Frame} (h : Rigid f) : Rigid f.symm := by
  obtain ⟨M,rfl⟩ := h
  exact ⟨M.inv,Homeomorph.ext fun _ => rfl⟩

theorem Rigid.trans {f g : Frame} (h : Rigid f) (j : Rigid g) : Rigid (f.trans g) := by
  obtain ⟨M,rfl⟩ := h
  obtain ⟨N,rfl⟩ := j
  exact ⟨N.comp M,Homeomorph.ext fun z => (N.comp_act M z).symm⟩

end QuarterTurns.FourKey
