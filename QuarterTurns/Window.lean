import QuarterTurns.Clock

/-! Sliding windows and the reverse direction of the position test. Fix
all the other inputs and windows. A record stores the absolute coordinate
W, the colour c and the monitored private output β. The v index is the
first window, reindexed by the source position v = v₀ - τ. -/
namespace QuarterTurns.Window
open Position Function

variable {L : ℕ} [NeZero L]

def Inside (base w : Coord L) : Prop := ∃ j : Digit L, w = base + lift j

theorem digits : Bijective (fun p : Digit L × Digit L => high p.1 + lift p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change high i + lift j = high i' + lift j' at h
    have hh := congrArg (low L) h
    simp only [map_add, low_high, low_lift, zero_add] at hh
    subst j'
    rw [high_injective (add_right_cancel h)]
  · simp [Digit,Coord,ZMod.card]

variable {Y : Type}

/-- Constancy in the dummy high index at just one phase suffices.
Every record belongs to some aligned window, including those read at
another phase. -/
theorem phase (R : Coord L → Y → Prop) (out : Y → Digit L) (base : Coord L)
    (read : Digit L → Coord L × Y)
    (one : ∀ i, ∀ w y, Inside (base + high i) w → R w y → read i = (w,y))
    (constant : ∀ i, out (read i).2 = out (read 0).2)
    (w : Coord L) (y : Y) (hy : R w y) : out y = out (read 0).2 := by
  obtain ⟨⟨i,j⟩,he⟩ := digits.2 (w-base)
  have hw : Inside (base + high i) w := by
    refine ⟨j, ?_⟩
    change high i + lift j = w-base at he
    rw [add_assoc, he, add_sub_cancel]
  simpa only [one i w y hw hy] using constant i

variable {F G K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field G] [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K]

/-- At fixed target U and fixed private input, the batch (d,v,k)
contributes a source record. A target second window is translated back
by the second offset, with all arithmetic in C_(L²). -/
abbrev Record (L : ℕ) (F G K : Type) := Coord L × (F × G) × K

theorem active (a : Clock.Multiplier F)
    (small : L < Fintype.card G) (nd : ¬ Fintype.card F ∣ L)
    (R : (F × G) → Digit L → K → Record L F G K → Prop)
    (one : ∀ d v k (base : Coord L),
      ∃! r, R d v k r ∧ Inside base r.1)
    (c : Digit L → K → F × G)
    (reads : ∀ d v k r, R d v k r → r.2.1 = c v k)
    (offset : Digit L → Coord L) (base : Coord L)
    (cover : ∀ (t : F × G) (j : Digit L) (β : K),
      ∃ d v k r, R d v k r ∧ r.1 + offset v = base + lift j ∧
        r.2.1 + Clock.e a d = t ∧ r.2.2 = β) :
    ∃ v k k', c v k ≠ c v k' := by
  classical
  have pick (d : F × G) (v : Digit L) (k : K) :
      ∃ j : Digit L, ∃ r, R d v k r ∧ r.1 + offset v = base + lift j := by
    obtain ⟨r,⟨hr,j,hj⟩,_⟩ := one d v k (base - offset v)
    exact ⟨j,r,hr,by rw [hj]; abel⟩
  choose j r hr he using pick
  have uniq (d : F × G) (v : Digit L) (k : K) (j' : Digit L) (r' : Record L F G K)
      (h : R d v k r') (e : r'.1 + offset v = base + lift j') :
      (j d v k,r d v k) = (j',r') := by
    have win (w : Coord L) (l : Digit L) (hw : w + offset v = base + lift l) :
        Inside (base-offset v) w := by
      exact ⟨l, by rw [eq_sub_iff_add_eq.mpr hw]; abel⟩
    have er := (one d v k (base-offset v)).unique
      ⟨hr d v k, win _ _ (he d v k)⟩ ⟨h,win _ _ e⟩
    have eq := he d v k
    rw [er,e] at eq
    have ej := congrArg (low L) (add_left_cancel eq)
    simp only [low_lift] at ej
    exact Prod.ext ej.symm er
  apply Clock.activity_of_bijective a c (by simpa [Digit,ZMod.card] using small)
    (by simpa [Digit,ZMod.card] using nd) (fun d v k => (j d v k,(r d v k).2.2))
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨t,l,b⟩
  obtain ⟨d,v,k,u,hu,hw,ht,hb⟩ := cover t l b
  obtain ⟨hl,eu⟩ := Prod.mk.inj (uniq d v k l u hu hw)
  refine ⟨(d,v,k), ?_⟩
  dsimp
  rw [hl,eu,hb,← reads d v k u hu,ht]

end QuarterTurns.Window
