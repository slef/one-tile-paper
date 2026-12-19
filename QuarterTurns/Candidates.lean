import QuarterTurns.Orbit

namespace QuarterTurns.Orbit
open Function Square
variable {n : ℕ} (hn : 0 < n)

abbrev Sample (n : ℕ) := Fin n × Fin n
def start (i : Sample n) : Cell := (2*i.1.val,2*i.2.val)

theorem phase_start (i : Sample n) (u : Cell) : phase (start i + u) = phase u := by
  simp [phase,start,Int.mul_add_emod_self_left]

theorem base_start (i : Sample n) : base (start i) = start i := by
  have h : phase (start i) = 0 := by simpa [show phase 0 = 0 by rfl] using phase_start i 0
  rw [base,h]; rfl

theorem small_starts (i j : Sample n) (u : Cell) :
    Near (side n - 1) (start i + u) (start j + u) := by
  simp [Near,start,side]
  omega

theorem separate (u : Cell) : Injective (fun i : Sample n => key hn (start i + u)) := by
  intro i j h
  have he : Aligned (side n) (base (start i + u)) (base (start j + u)) :=
    (same hn).mp h
  have e := aligned_spin (phase u) he
  simp only [base,phase_start,cancel cycleD] at e
  have := Mask.small_eq e (small_starts i j u)
  simp [start,Prod.ext_iff] at this
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem single_loop (u : Cell) (hu : ¬Aligned (side n) u 0) (i j : Sample n)
    (hi : key hn (start i) = key hn (start i+u))
    (hj : key hn (start j) = key hn (start j+u)) : i = j := by
  have ei := (same hn).mp hi
  have ej := (same hn).mp hj
  rw [base_start,base,phase_start] at ei ej
  generalize phase u = k at ei ej
  have h : Aligned (side n) (start i - back D k (start i+u))
      (start j - back D k (start j+u)) := by
    obtain ⟨a,ha⟩ := ei
    obtain ⟨b,hb⟩ := ej
    exact ⟨a-b,by rw [smul_sub, sub_eq_iff_eq_add.mpr (ha.trans (add_comm _ _)),
      sub_eq_iff_eq_add.mpr (hb.trans (add_comm _ _))]; abel⟩
  have near : Near (side n - 1) (start i - back D k (start i+u))
      (start j - back D k (start j+u)) := by
    fin_cases k <;> simp [Near,back,D,start,side] <;> omega
  have e := Mask.small_eq h near
  have hk : k ≠ 0 := by
    rintro rfl
    change Aligned (side n) (start i) (start i+u) at ei
    obtain ⟨a,ha⟩ := ei.symm
    exact hu ⟨a,by rw [zero_add]; exact add_left_cancel ha⟩
  fin_cases k
  · exact False.elim (hk rfl)
  all_goals
    simp [back,D,start,Prod.ext_iff] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end QuarterTurns.Orbit
