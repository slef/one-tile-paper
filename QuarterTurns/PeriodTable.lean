import QuarterTurns.ReductionMap

/-! A finite certificate for a doubly periodic tiling. At one target
cell a candidate consists of a rotation and a displacement from that
cell to the origin of the placed tile. Uniqueness compares the full
displacement, even if two candidates agree modulo the period. -/
namespace QuarterTurns.Periodic
open Function Certificate Numerical LeanTrominoes.PeriodicSubspaceTiling

abbrev Placement := ℕ × Cell
abbrev Table := ℕ × List Placement

def options (s : Shape) := candidates (QuarterTurns.encode s) 0

def key (m : ℕ) (z : Cell) (p : Placement) : Placement := (p.1,canon m (z+p.2))

def Check (s : Shape) (t : Table) :=
  0 < t.1 ∧ ∀ i ∈ List.range t.1, ∀ j ∈ List.range t.1,
    ∃ p ∈ options s, key t.1 (residue i j) p ∈ t.2 ∧
      ∀ q ∈ options s, key t.1 (residue i j) q ∈ t.2 → q = p

def Doubly (s : Shape) := ∃ n : ℤ, 0 < n ∧ Tiling n s

theorem Doubly.tiles {s : Shape} : Doubly s → Tiles s := by
  rintro ⟨_,_,P,_,h⟩
  exact ⟨P,h⟩

def shiftBy (z : Cell) : Equiv.Perm Placement where
  toFun p := (p.1,z+p.2)
  invFun p := (p.1,-z+p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem local_iff (s : Shape) (P : Set Placement) (z : Cell) :
    (∃! p, p ∈ P ∧ Covers s p z) ↔
      ∃! p, p ∈ options s ∧ (p.1,z+p.2) ∈ P := by
  symm
  apply (shiftBy z).existsUnique_congr
  intro p
  have eq : p ∈ options s ↔ Covers s (shiftBy z p) z := by
    rw [options,candidate]
    simp [Covers,shiftBy,add_assoc,add_eq_zero_iff_eq_neg]
    grind
  rw [eq]
  exact and_comm

theorem canon_shift (m : ℕ) (x v : Cell) :
    canon m (x + (m : ℤ) • v) = canon m x := by
  simp [canon,Int.add_mul_emod_self_left]

theorem divide (m : ℕ) (z : Cell) : ∃ v, z = canon m z + (m : ℤ) • v :=
  ⟨(z.1 / m,z.2 / m),by simp [canon,Int.emod_add_mul_ediv]⟩

theorem bounds {m : ℕ} (hm : 0 < m) (x : Cell) :
    ∃ i ∈ List.range m, ∃ j ∈ List.range m, canon m x = residue i j := by
  have pos : (0 : ℤ) < m := by exact_mod_cast hm
  have := Int.emod_nonneg x.1 pos.ne'
  have := Int.emod_nonneg x.2 pos.ne'
  have := Int.emod_lt_of_pos x.1 pos
  have := Int.emod_lt_of_pos x.2 pos
  refine ⟨(x.1 % m).toNat,List.mem_range.mpr (by omega),
    (x.2 % m).toNat,List.mem_range.mpr (by omega),?_⟩
  simp [canon,residue,Prod.ext_iff]; omega

variable {s : Shape} {t : Table}

theorem Check.sound (h : Check s t) : Doubly s := by
  let P : Set Placement := {p | (p.1,canon t.1 p.2) ∈ t.2}
  refine ⟨t.1,by exact_mod_cast h.1,P,?_,?_⟩
  · intro k x v
    simp only [P,Set.mem_ofPred_eq,canon_shift]
  intro z
  apply (local_iff _ _ _).mpr
  obtain ⟨i,hi,j,hj,e⟩ := bounds h.1 z
  have eq (p : Placement) : (p.1,z+p.2) ∈ P ↔ key t.1 (residue i j) p ∈ t.2 := by
    obtain ⟨v,hv⟩ := divide t.1 z
    rw [e] at hv
    have hz : z+p.2 = (residue i j + p.2) + (t.1 : ℤ) • v := by rw [hv]; abel
    simp only [P,key,Set.mem_ofPred_eq,hz,canon_shift]
  obtain ⟨p,hp,mem,unique⟩ := h.2 i hi j hj
  exact ⟨p,⟨hp,(eq p).mpr mem⟩,fun q hq => unique q hq.1 ((eq q).mp hq.2)⟩

theorem tabulate {m : ℕ} (hm : 0 < m) {P : Set Placement} (rep : Repeats m P) :
    ∃ l : List Placement, ∀ k, k < 4 → ∀ x : Cell, (k,canon m x) ∈ l ↔ (k,x) ∈ P := by
  classical
  let box := (List.range 4).flatMap fun k => (List.range m).flatMap fun i =>
    (List.range m).map fun j => (k,residue i j)
  refine ⟨box.filter (fun p => decide (p ∈ P)),?_⟩
  intro k hk x
  obtain ⟨i,hi,j,hj,e⟩ := bounds hm x
  have mem : (k,canon m x) ∈ box :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_flatMap.mpr
      ⟨i,hi,List.mem_map.mpr ⟨j,hj,by rw [e]⟩⟩⟩
  rw [List.mem_filter,and_iff_right mem,decide_eq_true_eq]
  obtain ⟨v,hv⟩ := divide m x
  exact (rep k (canon m x) v).symm.trans (by rw [← hv])

theorem check_iff (s : Shape) : Doubly s ↔ ∃ t, Check s t := by
  refine ⟨?_,fun ⟨_,h⟩ => h.sound⟩
  rintro ⟨n,hn,P,rep,cover⟩
  lift n to ℕ using hn.le
  have pos : 0 < n := by exact_mod_cast hn
  obtain ⟨l,hl⟩ := tabulate pos rep
  refine ⟨(n,l),pos,?_⟩
  intro i _ j _
  let z := residue i j
  obtain ⟨p,⟨hp,mem⟩,unique⟩ := (local_iff _ _ z).mp (cover z)
  refine ⟨p,hp,(hl p.1 ((candidate s p).mp hp).1 _).mpr mem,?_⟩
  intro q hq mq
  exact unique q ⟨hq,(hl q.1 ((candidate s q).mp hq).1 _).mp mq⟩

end QuarterTurns.Periodic
