import QuarterTurns.AxisData
import QuarterTurns.Background

/-! Disjoint roles for all the prime factors of the circuit quotient.
The frame uses the same two control channels as an address axis. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Number
attribute [local instance] Circuit.primeFact
variable {N p q : ℕ} {l : List Shape}

abbrev Line (N p q : ℕ) (l : List Shape) := Option (Axes N p q l)

def name : Line N p q l → Tag
  | none => (11,0,false)
  | some i => tag i

variable [NeZero N] [NeZero p] [NeZero q]

theorem name_inj : Injective (name (N := N) (p := p) (q := q) (l := l)) := by
  have bound (i : Axes N p q l) : (tag i).1 ≤ 10 := by
    rcases i with (_|_|_|_|_|_)|⟨(_|_|_|_|_),_⟩ <;> simp [tag]
  have ne (i : Axes N p q l) : tag i ≠ (11,0,false) := by
    intro e
    have := bound i
    rw [e] at this
    exact (by decide : ¬11 ≤ 10) this
  rintro (_|i) (_|j) e
  · rfl
  · exact (ne j e.symm).elim
  · exact (ne i e).elim
  · exact congrArg some (tag_inj e)

abbrev Slot (N p q : ℕ) (l : List Shape) := Fin 14 ⊕ (Line N p q l × Fin 10)

def idx : Slot N p q l → ℕ
  | .inl n => n.val
  | .inr (i,r) => start (name i) + r.val

theorem idx_inj : Injective (idx (N := N) (p := p) (q := q) (l := l)) := by
  rintro (a|⟨i,r⟩) (b|⟨j,s⟩) e <;> simp only [idx,start] at e
  · exact congrArg Sum.inl (Fin.ext e)
  · omega
  · omega
  · have eq : name i = name j := Encodable.encode_injective (by omega)
    have rs : r = s := Fin.ext (by omega)
    rw [name_inj eq,rs]

abbrev Private := {n : Fin 14 // n = 5 ∨ n = 6 ∨ n = 12 ∨ n = 13}
abbrev Small := {n : Fin 14 // n ≠ 2 ∧ n ≠ 9 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 12 ∧ n ≠ 13}
abbrev Pair (N p q : ℕ) (l : List Shape) := Private ⊕ Line N p q l
abbrev Single (N p q : ℕ) (l : List Shape) :=
  Small ⊕ {u : Line N p q l × Fin 10 // u.2 ≠ 3 ∧
    (u.1.isNone → u.2 ≠ 0 ∧ u.2 ≠ 4 ∧ u.2 ≠ 7)}

def doubleSlot : Pair N p q l → Slot N p q l
  | .inl n => .inl n.val
  | .inr i => .inr (i,3)

def singleSlot : Single N p q l → Slot N p q l
  | .inl n => .inl n.val
  | .inr u => .inr u.val

noncomputable abbrev big (i : Pair N p q l) := prime N (idx (doubleSlot i))
noncomputable abbrev little (i : Single N p q l) := prime N (idx (singleSlot i))

theorem pairs : Pairwise (fun i j : Pair N p q l => (big i).Coprime (big j)) := by
  intro i j h
  apply Parameters.coprime
  intro e
  apply h
  have eq := idx_inj e
  cases i <;> cases j <;> simp [doubleSlot,Subtype.val_inj] at eq ⊢ <;> exact eq

theorem singles : Pairwise (fun i j : Single N p q l => (little i).Coprime (little j)) := by
  intro i j h
  apply Parameters.coprime
  intro e
  apply h
  have eq := idx_inj e
  cases i <;> cases j <;> simp [singleSlot,Subtype.val_inj] at eq ⊢ <;> exact eq

theorem separate (i : Pair N p q l) (j : Single N p q l) : (big i).Coprime (little j) := by
  apply Parameters.coprime
  intro e
  have eq := idx_inj e
  rcases i with ⟨n,h⟩ | i <;> rcases j with ⟨k,g⟩ | ⟨⟨a,r⟩,g⟩ <;>
    simp only [doubleSlot,singleSlot,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
      reduceCtorEq] at eq <;> grind

omit [NeZero N] [NeZero p] [NeZero q] in
theorem reserve (i : Slot N p q l) (h : i ≠ .inl 2 ∧ i ≠ .inl 9) :
    idx i ≠ 2 ∧ idx i ≠ 9 := by
  rcases i with n | ⟨a,b⟩
  · simp only [ne_eq,Sum.inl.injEq] at h
    simp only [idx]
    omega
  · simp only [idx,start]
    omega

omit [NeZero N] [NeZero p] [NeZero q] in
theorem big_free (i : Pair N p q l) : idx (doubleSlot i) ≠ 2 ∧ idx (doubleSlot i) ≠ 9 := by
  apply reserve
  rcases i with ⟨n,h⟩ | i <;> simp [doubleSlot]
  omega

omit [NeZero N] [NeZero p] [NeZero q] in
theorem little_free (i : Single N p q l) : idx (singleSlot i) ≠ 2 ∧ idx (singleSlot i) ≠ 9 := by
  apply reserve
  rcases i with ⟨n,h⟩ | i <;> simp [singleSlot]
  omega

end QuarterTurns.Circuit.Layout
