import QuarterTurns.MaskGrid

/-! A chart described by two finite lists of representatives.
The first row of the deck selects one offset at each point. -/
namespace QuarterTurns.Mask
open Function Certificate Certificate.PR Layers Lift Numerical Orbit Square Read
noncomputable section

def transversal (d : ℕ) (A B : Shape) :=
  (∀ z ∈ grid d, ∃ a ∈ A, ∃ b ∈ B, Aligned d z (a-b)) ∧
  ∀ a ∈ A, ∀ b ∈ B, ∀ u ∈ A, ∀ v ∈ B, Aligned d (a-b) (u-v) → a = u ∧ b = v

def atOrigin (d : ℕ) (a b z : Cell) := a - b + (d : ℤ) • z

theorem origins {d : ℕ} (hd : 0 < d) {A B : Shape} (h : transversal d A B) :
    Bijective (fun p : Members A × Members B × Cell => atOrigin d p.1.val p.2.1.val p.2.2) := by
  constructor
  · rintro ⟨a,b,x⟩ ⟨u,v,y⟩ (e : a.val-b.val + (d : ℤ) • x = u.val-v.val + (d : ℤ) • y)
    obtain ⟨ha,hb⟩ := h.2 _ (List.mem_toFinset.mp a.property) _ (List.mem_toFinset.mp b.property)
      _ (List.mem_toFinset.mp u.property) _ (List.mem_toFinset.mp v.property)
      ⟨y-x,by rw [smul_sub,← add_sub_assoc,← e,add_sub_cancel_right]⟩
    rw [ha,hb] at e
    have hz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have g := add_left_cancel e
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at g
    exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb)
      (Prod.ext (mul_left_cancel₀ hz g.1) (mul_left_cancel₀ hz g.2)))
  · intro z
    obtain ⟨a,ha,b,hb,e⟩ := h.1 _ (inside hd z)
    obtain ⟨x,hx⟩ := Aligned.trans (Periodic.divide d z) e
    exact ⟨(⟨a,List.mem_toFinset.mpr ha⟩,⟨b,List.mem_toFinset.mpr hb⟩,x),hx.symm⟩

abbrev baseRow (p : Data) := (clean p.1 p.2.2).1
def orient (r : Bool) (x : Cell) := if r then J x else x
def region (p : Data) (e : Shape) (r : Bool) := orient r ⁻¹' cells p.1 e

theorem full_row {p : Data} {e : Shape} (hp : Legal p) (ok : passes p.1 p.2.2 e)
    (r : Bool) (z : Cell) : ∃! b : Members (baseRow p), z - b.val ∈ region p e r := by
  let k : Fin 4 := if r then 1 else 0
  have hk : k ∈ rotations4 := by cases r <;> simp [k,rotations4]
  have first : baseRow p ∈ bases (clean p.1 p.2.2) := List.mem_cons_self
  have h := (exactly_iff _ _).mp (ok _ first k hk _ (inside hp.1 (orient r z)))
  have eq (b : Members (baseRow p)) :
      canon p.1 (orient r z) - spin J k b.val ∈ cells p.1 e ↔ z - b.val ∈ region p e r := by
    obtain ⟨v,hv⟩ := Periodic.divide p.1 (orient r z)
    have f : orient r (z - b.val) = orient r z - spin J k b.val := by
      cases r <;> simp [orient,k,spin,J,Prod.ext_iff]; abel
    change _ ↔ orient r (z - b.val) ∈ cells p.1 e
    conv_rhs => rw [f,hv,add_sub_right_comm,cell_shift]
  exact (existsUnique_congr eq).mp h

variable (p : Data) (e : Shape) (r : Bool) (hp : Legal p) (ok : passes p.1 p.2.2 e)
def atPlane (a z : Cell) := ((full_row hp ok r (a + (p.2.1 : ℤ) • z)).exists).choose

theorem atPlane_iff (a : Cell) (b : Members (baseRow p)) (z : Cell) :
    atOrigin p.2.1 a b.val z ∈ region p e r ↔ b = atPlane p e r hp ok a z := by
  unfold atOrigin atPlane
  rw [sub_add_eq_add_sub]
  have h := full_row hp ok r (a + (p.2.1 : ℤ) • z)
  exact ⟨fun hb => h.unique hb h.exists.choose_spec,fun eq => eq.symm ▸ h.exists.choose_spec⟩

def same (a z t : Cell) :=
  ∀ b ∈ baseRow p, atOrigin p.2.1 a b z ∈ region p e r ↔ atOrigin p.2.1 a b t ∈ region p e r

theorem same_iff (a z t : Cell) :
    same p e r a z t ↔ atPlane p e r hp ok a z = atPlane p e r hp ok a t := by
  constructor
  · intro h
    let b := atPlane p e r hp ok a z
    exact (atPlane_iff p e r hp ok a b t).mp
      ((h _ (List.mem_toFinset.mp b.property)).mp ((atPlane_iff p e r hp ok a b z).mpr rfl))
  · intro h b hb
    let u : Members (baseRow p) := ⟨b,List.mem_toFinset.mpr hb⟩
    exact (atPlane_iff p e r hp ok a u z).trans (h.symm ▸ (atPlane_iff p e r hp ok a u t).symm)

theorem split_iff {A : Shape} (chart : transversal p.2.1 A (baseRow p)) :
    Partition p.2.1 (region p e r) ↔ ∀ a ∈ A, ∃ U, Respects (atPlane p e r hp ok a) U := by
  have c := chartOfOrigins (c := fun a : Members A => atPlane p e r hp ok a.val)
    (fun a b => a.val - b.val) (origins hp.2.1 chart)
    (fun a => atPlane_iff p e r hp ok a.val)
  rw [Read.partition_iff c]
  simp [Members]

end
end QuarterTurns.Mask
