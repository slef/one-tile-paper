import QuarterTurns.Read

/-! Section 5. A nonconstant word of period coprime to three forces
a horizontal bar through the column. -/
namespace QuarterTurns.Runs
open Lift Read

variable {B : Set (Bool × Cell)} {Y : Type}

def Vertical (B : Set (Bool × Cell)) (x y : ℤ) := (true,(x,y)) ∈ B

def Crosses (B : Set (Bool × Cell)) (x : ℤ) :=
  ∃ i j : ℤ, (false,(i,j)) ∈ B ∧ i-1 ≤ x ∧ x ≤ i+1

theorem cover_column (cover : Function.Surjective (points 1 B)) (x : ℤ)
    (none : ¬ Crosses B x) (y : ℤ) :
    Vertical B x (y-1) ∨ Vertical B x y ∨ Vertical B x (y+1) := by
  obtain ⟨⟨⟨⟨k,i,j⟩,hp⟩,t⟩,he⟩ := cover (x,y)
  cases k
  · exfalso
    refine none ⟨i,j,hp,?_⟩
    simp [points,barPoint,Prod.ext_iff] at he
    omega
  · simp [points,barPoint,Prod.ext_iff] at he
    obtain ⟨rfl,hj⟩ := he
    have eq : j = y-1 ∨ j = y ∨ j = y+1 := by omega
    rcases eq with rfl|rfl|rfl
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)

theorem separated (inj : Function.Injective (points 1 B)) {x y : ℤ}
    (h : Vertical B x y) : ¬ Vertical B x (y+1) ∧ ¬ Vertical B x (y+2) := by
  have far (z : ℤ) (hz : Vertical B x z) (j : Fin 3)
      (e : y+1 = z + (j.val - 1 : ℤ)) : y = z := by
    have eq := inj (a₁ := (⟨(true,(x,y)),h⟩,2)) (a₂ := (⟨(true,(x,z)),hz⟩,j))
      (by simp [points,barPoint,Prod.ext_iff]; omega)
    exact congrArg (fun p : Entries B => p.1.val.2.2) eq
  constructor
  · intro hn; have := far _ hn 1 (by simp); omega
  · intro hn; have := far _ hn 0 (by simp; omega); omega

theorem adjacent {f : ℤ → Y} (h : ∃ a b, f a ≠ f b) : ∃ y, f y ≠ f (y+1) := by
  by_contra! same
  obtain ⟨a,b,hn⟩ := h
  apply hn
  clear hn
  induction b using Int.inductionOn' (b := a) with
  | zero => rfl
  | succ k _ ih => exact ih.trans (same k)
  | pred k _ ih => exact ih.trans (by simpa using (same (k-1)).symm)

theorem forced_horizontal (f : Cell → Y) (tile : Respects f B) (x : ℤ)
    (q : ℕ) (nq : ¬ 3 ∣ q)
    (period : ∀ y, f (x,y+q) = f (x,y))
    (change : ∃ i j, f (x,i) ≠ f (x,j)) : Crosses B x := by
  by_contra none
  have cover := cover_column tile.1.2 x none
  have cut (y : ℤ) (hy : f (x,y) ≠ f (x,y+1)) : Vertical B x (y-1) := by
    rcases cover y with h|h|h
    · exact h
    · have he := tile.2 (true,(x,y)) h 2
      exact False.elim (hy (by simpa [barPoint, Prod.mk_add_mk] using he.symm))
    · have he := tile.2 (true,(x,y+1)) h 0
      exact False.elim (hy (by simpa [barPoint, Prod.mk_add_mk] using he))
  obtain ⟨y,hy⟩ := adjacent (f := fun i => f (x,i)) change
  have first := cut y hy
  have last : Vertical B x (y-1+q) := by
    rw [show y-1+q = y+q-1 by omega]
    apply cut
    rw [period, show y+(q:ℤ)+1 = y+1+q by omega, period]
    exact hy
  have chain (k : ℕ) : Vertical B x (y-1+3*(k:ℤ)) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      let z := y-1+3*(k:ℤ)
      have hs := separated tile.1.1 ih
      rcases cover (z+2) with h|h|h
      · exact False.elim (hs.1 (by convert h using 1; unfold z; omega))
      · exact False.elim (hs.2 h)
      · convert h using 1
        unfold z
        omega
  obtain ⟨h₁,h₂⟩ := separated tile.1.1 (chain (q/3))
  have mod : q%3 ≠ 0 := fun h => nq (Nat.dvd_of_mod_eq_zero h)
  by_cases r : q%3 = 1
  · exact h₁ (by convert last using 1; omega)
  · exact h₂ (by convert last using 1; omega)


/-- The selected column must belong to a whole horizontal triple of
selected columns. Only the column under consideration needs a witness
colouring. Other columns need not use the same colouring. -/
theorem selected_triple (f : Cell → Y) (tile : Respects f B) (x : ℤ)
    (q : ℕ) (nq : ¬ 3 ∣ q)
    (period : ∀ y, f (x,y+q) = f (x,y))
    (change : ∃ i j, f (x,i) ≠ f (x,j)) (selected : ℤ → Prop)
    (bit : ∀ i j i' j', f (i,j) = f (i',j') → (selected i ↔ selected i'))
    (hx : selected x) :
    ∃ i, i-1 ≤ x ∧ x ≤ i+1 ∧ selected (i-1) ∧ selected i ∧ selected (i+1) := by
  obtain ⟨i,j,h,hl,hr⟩ := forced_horizontal f tile x q nq period change
  have left : selected (i-1) ↔ selected i := by
    apply bit _ j _ j
    simpa [barPoint, Prod.mk_add_mk, sub_eq_add_neg] using tile.2 (false,(i,j)) h 0
  have right : selected (i+1) ↔ selected i := by
    apply bit _ j _ j
    simpa [barPoint, Prod.mk_add_mk] using tile.2 (false,(i,j)) h 2
  have mid : selected i := by
    rcases (show x = i-1 ∨ x = i ∨ x = i+1 by omega) with rfl|rfl|rfl
    · exact left.mp hx
    · exact hx
    · exact right.mp hx
  exact ⟨i,hl,hr,left.mpr mid,mid,right.mpr mid⟩

end QuarterTurns.Runs
