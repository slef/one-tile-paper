import QuarterTurns.Clock

/-! Block sizes and shared permutations for two seeds. -/
namespace QuarterTurns.Slots
open Function Blocks

/-- A private alphabet can be partitioned into blocks of the two clock sizes. -/
theorem partition {a b r : ℕ} (co : b.Coprime a) (ha : 1 < a) (large : a*b < r) :
    ∃ m n, r = m*a + n*b := by
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime co ha
  let n := i*r % a
  have hn : n < a := Nat.mod_lt _ (by omega)
  have he : n*b ≡ r [MOD a] := by
    have e : b*i ≡ 1 [MOD a] := by
      unfold Nat.ModEq
      rw [hi,Nat.mod_eq_of_lt ha]
    have hn' : n ≡ i*r [MOD a] := Nat.mod_mod _ _
    calc
      n*b ≡ i*r*b [MOD a] := hn'.mul_right _
      _ = b*i*r := by ring
      _ ≡ 1*r [MOD a] := e.mul_right _
      _ = r := one_mul _
  have bound : n*b ≤ r := (Nat.mul_le_mul_right b hn.le).trans large.le
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' bound).mp he
  exact ⟨m,n,by rw [Nat.mul_comm m a]; omega⟩

theorem private_blocks (A B K : Type) [Fintype A] [Fintype B] [Fintype K]
    (co : (Fintype.card B).Coprime (Fintype.card A)) (ha : 1 < Fintype.card A)
    (large : Fintype.card A * Fintype.card B < Fintype.card K) :
    ∃ m n : ℕ, Nonempty (K ≃ Slot (Fin m) (Fin n) A B) := by
  obtain ⟨m,n,h⟩ := partition co ha large
  exact ⟨m,n,⟨Fintype.equivOfCardEq (by simp [Slot,h])⟩⟩

/-- The first region has only seed one active, the second has only seed
two active, and both are inactive in the remaining product blocks. -/
abbrev Regions (m n k : ℕ) (A B : Type) :=
  (Fin m × B) ⊕ (Fin n × A) ⊕ (Fin k × A × B)

theorem sizes {a b L : ℕ} (co : b.Coprime a) (ha : 1 < a) (hb : 1 < b)
    (large : 2*(a*b) < L) (res : L ≡ 1 [MOD a*b]) :
    ∃ m n k, 0 < m ∧ 0 < n ∧ L = m*b + (n*a + k*(a*b)) := by
  obtain ⟨m,hm,em⟩ := Nat.exists_mul_mod_eq_one_of_coprime co ha
  obtain ⟨n,hn,en⟩ := Nat.exists_mul_mod_eq_one_of_coprime co.symm hb
  have pm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at em)
  have pn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at en)
  have e₁ : m*b+n*a ≡ 1 [MOD a] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right, Nat.mul_comm m b,em,Nat.mod_eq_of_lt ha]
  have e₂ : m*b+n*a ≡ 1 [MOD b] := by
    unfold Nat.ModEq
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mul_comm n a,en,Nat.mod_eq_of_lt hb]
  have bound : m*b+n*a ≤ L := by
    have bm := Nat.mul_le_mul_right b hm.le
    have bn := Nat.mul_le_mul_right a hn.le
    rw [Nat.mul_comm b a] at bn
    omega
  have eq : m*b+n*a ≡ L [MOD a*b] :=
    ((Nat.modEq_and_modEq_iff_modEq_mul co.symm).mp ⟨e₁,e₂⟩).trans res.symm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' bound).mp eq
  exact ⟨m,n,k,pm,pn,by rw [Nat.mul_comm k _]; omega⟩

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Rotate both inactive labels on the same position set. -/
def rotate {m n k : ℕ} (a : A) (b : B) : Regions m n k A B → Regions m n k A B
  | .inl (i,y) => .inl (i,y+b)
  | .inr (.inl (i,x)) => .inr (.inl (i,x+a))
  | .inr (.inr (i,x,y)) => .inr (.inr (i,x+a,y+b))

theorem shared {m n k : ℕ} (a : A) (b : B) :
    Bijective (rotate (m:=m) (n:=n) (k:=k) a b) := by
  have inverse (s : A) (t : B) (v : Regions m n k A B) :
      rotate (-s) (-t) (rotate s t v) = v := by
    rcases v with ⟨i,y⟩ | (⟨i,x⟩ | ⟨i,x,y⟩) <;> simp [rotate]
  exact ⟨(show LeftInverse (rotate (-a) (-b)) (rotate (m:=m) (n:=n) (k:=k) a b)
    from inverse a b).injective,fun v => ⟨rotate (-a) (-b) v,by simpa using inverse (-a) (-b) v⟩⟩

end QuarterTurns.Slots
