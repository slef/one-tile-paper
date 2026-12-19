import QuarterTurns.Position

/-! Block inversion in §4.1. A slot contains a block identifier and a
cyclic label. The source and target enumerations of slots can differ.
For an inactive seed the position itself carries the label. -/

namespace QuarterTurns.Blocks
open Function Position

variable {A B D I J : Type} [AddCommGroup A] [AddCommGroup B]

abbrev Slot (I J A B : Type) := (I × A) ⊕ (J × B)

structure Clock (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  e : A × B → A × B
  ρ : A × B → A × B
  row : Injective fun d => ((e d).1 + (ρ d).1, (e d).2)
  col : Injective fun d => ((e d).1, (e d).2 + (ρ d).2)

def label : Slot I J A B → A × B
  | .inl (_,h) => (h,0)
  | .inr (_,h) => (0,h)

def advance (s : A × B) : Slot I J A B → Slot I J A B
  | .inl (i,h) => .inl (i,h+s.1)
  | .inr (j,h) => .inr (j,h+s.2)

variable (C : Clock A B) (s : A × B)

def step (a : (A × B) × Slot I J A B) : (A × B) × Slot I J A B :=
  (C.e a.1 + label a.2, advance (s - C.ρ a.1) a.2)

private theorem eliminate {G : Type} [AddCommGroup G] {e e' r r' h h' t : G}
    (hc : e+h = e'+h') (hb : h+(t-r) = h'+(t-r')) : e+r = e'+r' := by
  calc
    _ = (e+h) + t - (h+(t-r)) := by abel
    _ = (e'+h') + t - (h'+(t-r')) := by rw [hc,hb]
    _ = _ := by abel

theorem step_injective : Injective (step (I := I) (J := J) C s) := by
  rintro ⟨d,⟨i,h⟩|⟨i,h⟩⟩ ⟨d',⟨j,h'⟩|⟨j,h'⟩⟩ he <;>
    simp [step, label, advance, Prod.ext_iff] at he
  · obtain ⟨⟨hc,hy⟩,rfl,hb⟩ := he
    have hd : d = d' := C.row (Prod.ext (eliminate hc hb) hy)
    subst d'
    rw [add_left_cancel hc]
  · obtain ⟨⟨hx,hc⟩,rfl,hb⟩ := he
    have hd : d = d' := C.col (Prod.ext hx (eliminate hc hb))
    subst d'
    rw [add_left_cancel hc]

/-- Decode the target slot after its label has been advanced. This includes
any fixed permutation of slots due to the other seed's clock. -/
def run (src dst : D ≃ Slot I J A B) (d : A × B) (k : D) : (A × B) × D :=
  (C.e d + label (src k), dst.symm (advance (s - C.ρ d) (src k)))

theorem run_injective (src dst : D ≃ Slot I J A B) :
    Injective (fun dk : (A × B) × D => run C s src dst dk.1 dk.2) := by
  rintro ⟨d,k⟩ ⟨d',k'⟩ he
  simp only [run, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at he
  have hh : (d,src k) = (d',src k') :=
    step_injective C s (Prod.ext he.1 he.2)
  simpa using hh

variable {L : ℕ} [NeZero L] [Fintype A] [Fintype B] [Fintype D]

/-- Complete even-turn position batch. Private digit and line position
are partitioned jointly into blocks. -/
theorem even_batch (rev : Bool)
    (src dst : (Digit L × D) ≃ Slot I J A B) (extra : A × B) :
    Bijective (parallelMap rev
      (fun v x => (run C s src dst x.1 (v,x.2)).2.1)
      (fun v x => let y := run C s src dst x.1 (v,x.2)
                  (y.1 + extra, y.2.2))) := by
  apply parallel_bijective
  rintro ⟨v,d,k⟩ ⟨v',d',k'⟩ he
  simp only [Prod.mk.injEq, add_left_inj] at he
  have hh : (d,v,k) = (d',v',k') :=
    run_injective C s src dst (Prod.ext he.2.1 (Prod.ext he.1 he.2.2))
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using hh
  rfl

/-- Complete odd-turn position batch. At fixed v the extra term from
the first digit is constant. Z may still depend on the clock. -/
theorem odd_batch (rev : Bool)
    (src dst : D ≃ Slot I J A B) (extra : Digit L → A × B)
    (Z : Digit L → ((A × B) × D) → Digit L) :
    Bijective (perpendicularMap rev Z
      (fun v x => let y := run C s src dst x.1 x.2
                  (y.1 + extra v, y.2))) := by
  apply perpendicular_bijective
  intro v x x' he
  simp only [Prod.mk.injEq, add_left_inj] at he
  exact run_injective C s src dst (Prod.ext he.1 he.2)

end QuarterTurns.Blocks
