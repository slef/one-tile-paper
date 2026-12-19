import QuarterTurns.Square
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-! A transversal for the affine quarter-turn action. Parity fixes a
unique orientation in each orbit, even after reduction modulo 32 n. -/
namespace QuarterTurns.Orbit
open Function Square
variable {n : ℕ} {C : Type}

def side (n : ℕ) : ℤ := 32 * n

theorem positive (hn : 0 < n) : 0 < side n := by unfold side; omega

abbrev Coord (n : ℕ) := ↥(Finset.Ico (0 : ℤ) (side n))
abbrev Grid (n : ℕ) := Coord n × Coord n

def point (a : Grid n) : Cell := (a.1.val,a.2.val)

theorem inside (a : Grid n) :
    0 ≤ (point a).1 ∧ (point a).1 < side n ∧ 0 ≤ (point a).2 ∧ (point a).2 < side n :=
  ⟨(Finset.mem_Ico.mp a.1.property).1,(Finset.mem_Ico.mp a.1.property).2,
    Finset.mem_Ico.mp a.2.property⟩

theorem point_inj : Injective (point (n := n)) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

variable (hn : 0 < n)
def residue (x : ℤ) : Coord n :=
  ⟨x % side n,Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (positive hn).ne',Int.emod_lt_of_pos _ (positive hn)⟩⟩

def index (x : Cell) : Grid n := (residue hn x.1,residue hn x.2)
def quot (n : ℕ) (x : Cell) : Cell := (x.1 / side n,x.2 / side n)

theorem decompose (x : Cell) : point (index hn x) + side n • quot n x = x := by
  ext <;> simp [point,index,residue,quot,Int.emod_add_mul_ediv]

theorem reduce (a : Grid n) : index hn (point a) = a := by
  obtain ⟨h,i,j,k⟩ := inside a
  exact Prod.ext (Subtype.ext (Int.emod_eq_of_lt h i)) (Subtype.ext (Int.emod_eq_of_lt j k))

theorem same {x y : Cell} : index hn x = index hn y ↔ Aligned (side n) x y := by
  constructor
  · intro h
    refine ⟨quot n x - quot n y,?_⟩
    have e := decompose hn x
    rw [h] at e
    calc
      _ = _ := e.symm
      _ = point (index hn y) + side n • quot n y + side n • (quot n x - quot n y) := by rw [smul_sub]; abel
      _ = _ := by rw [decompose]
  · rintro ⟨v,rfl⟩
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [index,residue,Int.add_mul_emod_self_left]

def phase (x : Cell) : Fin 4 :=
  if x.1 % 2 = 0 then (if x.2 % 2 = 0 then 0 else 3)
  else (if x.2 % 2 = 0 then 1 else 2)

def spin (r : C → C) (k : Fin 4) (c : C) : C :=
  match k.val with
  | 0 => c
  | 1 => r c
  | 2 => r (r c)
  | _ => r (r (r c))

def back (r : C → C) (k : Fin 4) (c : C) : C :=
  match k.val with
  | 0 => c
  | 1 => r (r (r c))
  | 2 => r (r c)
  | _ => r c

def Cycle (r : C → C) := ∀ c, r (r (r (r c))) = c

theorem cycleD : Cycle D := by intro x; simp [D]

theorem cancel {r : C → C} (h : Cycle r) (k : Fin 4) (c : C) :
    spin r k (back r k c) = c := by
  fin_cases k <;> first | rfl | exact h _

theorem phase_D (x : Cell) : phase (D x) = phase x + 1 := by
  by_cases hx : x.1 % 2 = 0 <;> by_cases hy : x.2 % 2 = 0
  all_goals first
    | simp [phase,D,hx,hy,show (1-x.2) % 2 ≠ 0 by omega]
    | simp [phase,D,hx,hy,show (1-x.2) % 2 = 0 by omega]

theorem step {r : C → C} (h : Cycle r) (k : Fin 4) (c : C) :
    spin r (k+1) c = r (spin r k c) := by
  fin_cases k <;> first | rfl | exact (h _).symm

theorem phase_eq {x y : Cell} (h : Aligned (side n) x y) : phase x = phase y := by
  obtain ⟨v,rfl⟩ := h
  simp only [phase,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,side,mul_assoc]
  split_ifs <;> first | rfl | omega

theorem aligned_D {x y : Cell} (h : Aligned (side n) x y) :
    Aligned (side n) (D x) (D y) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨J v,by simp [D,J,Prod.ext_iff]; omega⟩

theorem aligned_spin (k : Fin 4) {x y : Cell} (h : Aligned (side n) x y) :
    Aligned (side n) (spin D k x) (spin D k y) := by
  fin_cases k
  · exact h
  · exact aligned_D h
  · exact aligned_D (aligned_D h)
  · exact aligned_D (aligned_D (aligned_D h))

def base (x : Cell) := back D (phase x) x
def key (x : Cell) := index hn (base x)

theorem key_D (x : Cell) : key hn (D x) = key hn x := by
  unfold key base
  rw [phase_D]
  congr 1
  generalize phase x = k
  fin_cases k <;> first | rfl | exact cycleD x

theorem key_eq {x y : Cell} (h : Aligned (side n) x y) : key hn x = key hn y := by
  unfold key base
  rw [phase_eq h,same]
  generalize phase y = k
  fin_cases k
  · exact h
  · exact aligned_D (aligned_D (aligned_D h))
  · exact aligned_D (aligned_D h)
  · exact aligned_D h

end QuarterTurns.Orbit
