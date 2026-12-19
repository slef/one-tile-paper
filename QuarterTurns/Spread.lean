import QuarterTurns.Reduction
import QuarterTurns.Orbit
import Mathlib.GroupTheory.OrderOfElement

/-! Bounded generators of the kernel and separated lifts for all rotations
and all single-entry modifications. -/
namespace QuarterTurns.Spread
open Function Square Lift Reduction Orbit
variable {G T : Type} [AddCommGroup G] [Fintype G] (π : Cell →+ G)

def bound (G : Type) [Fintype G] : ℤ := Fintype.card G

theorem bound_pos (G : Type) [Fintype G] [Nonempty G] : 0 < bound G := by
  unfold bound
  exact_mod_cast Fintype.card_pos (α := G)

theorem multiple (x : Cell) : π (bound G • x) = 0 := by
  rw [map_zsmul,bound,natCast_zsmul,card_nsmul_eq_zero]

def basis : Set Cell := {x | π x = 0 ∧ Near (bound G) x 0}

theorem finite_basis : (basis π).Finite := by
  let s := Finset.Icc (-(bound G)) (bound G)
  refine (s ×ˢ s).finite_toSet.subset ?_
  rintro x ⟨_,h⟩
  rw [Finset.mem_coe,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  simp [Near] at h
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem spans : AddSubgroup.closure (basis π) = π.ker := by
  apply le_antisymm ((AddSubgroup.closure_le π.ker).mpr (fun _ hx => hx.1))
  intro x hx
  let m := bound G
  let y : Cell := (x.1 % m,x.2 % m)
  let z : Cell := (x.1 / m,x.2 / m)
  have e : y + m • z = x := by ext <;> simp [y,z,Int.emod_add_mul_ediv]
  have hm : 0 < m := bound_pos G
  have hy : y ∈ basis π := by
    refine ⟨?_,?_⟩
    · change π x = 0 at hx
      rw [← e,map_add,multiple,add_zero] at hx
      exact hx
    · have h₁ := Int.emod_nonneg x.1 hm.ne'
      have h₂ := Int.emod_nonneg x.2 hm.ne'
      have h₃ := Int.emod_lt_of_pos x.1 hm
      have h₄ := Int.emod_lt_of_pos x.2 hm
      change Near m y 0
      simp [Near,y]; omega
  have a : m • ((1,0) : Cell) ∈ basis π := ⟨multiple π _,by
    change Near m _ _
    simp [Near]; omega⟩
  have b : m • ((0,1) : Cell) ∈ basis π := ⟨multiple π _,by
    change Near m _ _
    simp [Near]; omega⟩
  let K := AddSubgroup.closure (basis π)
  have decomp : m • z = z.1 • (m • ((1,0) : Cell)) + z.2 • (m • ((0,1) : Cell)) := by
    simp [Prod.ext_iff,mul_comm]
  rw [← e,decomp]
  exact K.add_mem (AddSubgroup.subset_closure hy) (K.add_mem
    (K.zsmul_mem (AddSubgroup.subset_closure a) _) (K.zsmul_mem (AddSubgroup.subset_closure b) _))

def scale (m d : ℤ) := (2*m+2*d)*m+1

theorem projects (d : ℤ) (x : Cell) : π (scale (bound G) d • x) = π x := by
  rw [scale,add_smul,one_smul,mul_smul,map_add,map_zsmul,multiple,smul_zero,zero_add]

def Safe (m d : ℤ) (s : T → Cell) :=
  ∃ v : T → Cell, Injective v ∧ ∃ a : T → Cell,
    (∀ i, Near m (a i) 0) ∧ ∀ i, s i = scale m d • v i + a i

variable {m d : ℤ} {s : T → Cell}

theorem small_J {x : Cell} (h : Near m x 0) : Near m (J x) 0 := by
  simp [Near,J] at *; omega

theorem safe_J (h : Safe m d s) : Safe m d (J ∘ s) := by
  obtain ⟨v,hv,a,ha,e⟩ := h
  have hj : Injective J := by intro x y he; simpa [J,Prod.ext_iff,and_comm] using he
  refine ⟨J ∘ v,hj.comp hv,J ∘ a,fun i => small_J (ha i),fun i => ?_⟩
  simp [e,J,add_comm]

theorem safe_spin (h : Safe m d s) (k : Fin 4) : Safe m d (fun i => spin J k (s i)) := by
  fin_cases k
  · exact h
  · exact safe_J h
  · exact safe_J (safe_J h)
  · exact safe_J (safe_J (safe_J h))

def entry (d : ℤ) (s : T → Cell) (p : T × Bool × Fin 3) : Bool × Cell :=
  (p.2.1,s p.1 + displacement d p.2)

theorem offset_small (hd : 0 < d) (p : Bool × Fin 3) : Near d (displacement d p) 0 := by
  rcases p with ⟨k,j⟩
  cases k <;> fin_cases j <;> simp [displacement,barPoint,Near] <;> omega

theorem direct (h : Safe m d s) (hm : 0 < m) (hd : 0 < d) : Injective (entry d s) := by
  obtain ⟨v,hv,a,ha,e⟩ := h
  rintro ⟨i,k,j⟩ ⟨l,b,t⟩ he
  obtain ⟨rfl,eq⟩ := Prod.mk.inj he
  change s i + displacement d (k,j) = s l + displacement d (k,t) at eq
  have il : i = l := by
    let x := a i + displacement d (k,j)
    let y := a l + displacement d (k,t)
    have align : Aligned (scale m d) x y := by
      rw [e,e,add_assoc,add_assoc] at eq
      refine ⟨v l-v i,?_⟩
      change scale m d • v i + x = scale m d • v l + y at eq
      rw [smul_sub]
      calc
        x = scale m d • v i + x - scale m d • v i := by abel
        _ = _ := by rw [eq]; abel
    have near : Near (scale m d - 1) x y := by
      have big := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
        (show 0 ≤ 2*m+2*d by omega)
      have hi := ha i
      have hl := ha l
      have hj := offset_small hd (k,j)
      have ht := offset_small hd (k,t)
      simp only [x,y,Near,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,scale] at *
      omega
    have xy := Mask.small_eq align near
    rw [e,e,add_assoc,add_assoc] at eq
    change scale m d • v i + x = scale m d • v l + y at eq
    rw [xy] at eq
    have nz : scale m d ≠ 0 := by unfold scale; positivity
    have esc := add_right_cancel eq
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at esc
    exact hv (Prod.ext (mul_left_cancel₀ nz esc.1) (mul_left_cancel₀ nz esc.2))
  subst l
  have off := add_left_cancel eq
  have jt : j = t := by
    cases k <;> simp [displacement,barPoint,hd.ne'] at off <;> omega
  rw [jt]

variable [Fintype T]

def table (d : ℤ) (s : T → Cell) : Table := Finset.univ.image (entry d s)

noncomputable def shape (s : T → Cell) : Shape := Finset.univ.toList.map s

theorem mem_shape (x : Cell) : x ∈ shape s ↔ ∃ i, s i = x := by simp [shape]

theorem both [Nonempty T] (d : ℤ) (s : T → Cell) (k : Bool) :
    ∃ p, (k,p) ∈ table d s :=
  ⟨_,Finset.mem_image.mpr ⟨(Classical.arbitrary T,k,0),Finset.mem_univ _,rfl⟩⟩

theorem realizes (h : Safe m d s) (hm : 0 < m) (hd : 0 < d) :
    Nonempty (Direct d s (table d s)) := by
  let f : T × Bool × Fin 3 → ↥(table d s) := fun p =>
    ⟨entry d s p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩
  have bij : Bijective f := by
    refine ⟨fun _ _ eq => direct h hm hd (congrArg Subtype.val eq),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p,rfl⟩
  exact ⟨⟨Equiv.ofBijective f bij,fun _ _ _ => rfl⟩⟩

theorem bars (d : ℤ) (s : T → Cell) : HasBars (table d s) (shape s) d := by
  intro k x
  constructor
  · intro hx
    obtain ⟨⟨i,b,j⟩,_,eq⟩ := Finset.mem_image.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨s i,(mem_shape _).mpr ⟨i,rfl⟩,?_⟩
    cases b <;> fin_cases j <;> simp [displacement,barPoint,sub_eq_add_neg]
  · rintro ⟨v,hv,h⟩
    obtain ⟨i,rfl⟩ := (mem_shape _).mp hv
    apply Finset.mem_image.mpr
    rcases h with rfl|rfl|rfl
    · exact ⟨(i,k,1),Finset.mem_univ _,by cases k <;> simp [entry,displacement,barPoint]⟩
    · exact ⟨(i,k,2),Finset.mem_univ _,by cases k <;> simp [entry,displacement,barPoint]⟩
    · exact ⟨(i,k,0),Finset.mem_univ _,by
        cases k <;> simp [entry,displacement,barPoint,sub_eq_add_neg]⟩

end QuarterTurns.Spread
