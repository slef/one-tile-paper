import QuarterTurns.AxisIndex

/-! A comparison seed and two control seeds per address axis. Roles 0,1,2
are the small clocks, 3 is the line, 4,5,6 the large clocks and 7,8,9
the private alphabets. -/
namespace QuarterTurns.Circuit
open Parameters Address.Network PositionSeed Number Blocks
attribute [local instance] primeFact

abbrev field (N t j : ℕ) := ZMod (prime N (t+j))

structure AxisData (N t : ℕ) where
  line : Eigen.Data (prime N (t+3))
  left : Eigen.Data (prime N (t+0))
  right : Eigen.Data (prime N (t+4))
  m : Clock.Multiplier (field N t 0)
  n : Clock.Multiplier (field N t 4)
  r : ℕ
  i : ℕ
  j : ℕ
  slots : field N t 3 ≃ Option (Fin r × field N t 0)
  blocks : field N t 7 ≃ Slot (Fin i) (Fin j) (field N t 0) (field N t 4)
  control : PairData (prime N (t+3)) (prime N (t+8)) (prime N (t+9))
    (prime N (t+1)) (prime N (t+5)) (prime N (t+2)) (prime N (t+6))

namespace AxisData
variable {N t : ℕ}

noncomputable def alphabet (F : AxisData N t) : Alphabet (field N t 3) where
  A := field N t 0
  B := field N t 4
  K := field N t 7
  I := Fin F.i
  J := Fin F.j
  R := Fin F.r
  slot := F.slots
  blocks := F.blocks

theorem supply (N t : ℕ) : Nonempty (AxisData N t) := by
  obtain ⟨m⟩ := multiplier N (t+0)
  obtain ⟨n⟩ := multiplier N (t+4)
  obtain ⟨i,j,⟨blocks⟩⟩ := privates N (i := t+0) (j := t+4) (k := t+7)
    (by omega) (by omega) (by omega)
  have size := Parameters.pair N (i := t+0) (j := t+1) (k := t+3)
    (by omega) (by omega) (by omega)
  have res : prime N (t+3) ≡ 1 [MOD Fintype.card (field N t 0)] := by
    rw [ZMod.card]
    exact size.2.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨r,⟨slots⟩⟩ := Seed.single_count (A := field N t 0) _ res
  obtain ⟨control⟩ := supply_pair N (i := t+1) (j := t+2) (h := t+3) (k := t+5)
    (l := t+6) (x := t+8) (y := t+9)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨Eigen.prime _ (mod_four N (t+3)),Eigen.prime _ (mod_four N (t+0)),
    Eigen.prime _ (mod_four N (t+4)),m,n,r,i,j,slots,blocks,control⟩

end AxisData

variable {N p q : ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] {l : List Shape}

abbrev Letters (i : Axes N p q l) := field N (start (tag i)) 3

noncomputable def axisData (i : Axes N p q l) := Classical.choice (AxisData.supply N (start (tag i)))

noncomputable def alphabet (i : Axes N p q l) : Alphabet (Letters i) := (axisData i).alphabet

def Realized (s : Labels N p q l) :=
  s.Valid Letters ∧ network.Implements alphabet s.send (network.tables alphabet s.send)

/-- If the binary comparison problem is solvable, the canonical labels
work on the prime axes with all the comparison outputs. -/
theorem realization (size : Grid.Sizes N p q) (large : 6 ≤ N) (div : 3 ∣ N) :
    Problem (N,l) ↔ Realized (standard N p q l) := by
  rw [change_axes (D := Letters) size,and_iff_right large,and_iff_right div]
  constructor
  · intro h
    obtain ⟨bars,common⟩ := (characterize size).mp h
    refine ⟨valid size bars common,network.implements _ (planes p q bars ?_)⟩
    rwa [Grid.identity_label]
  · exact fun h => ⟨_,h.1⟩

end QuarterTurns.Circuit
