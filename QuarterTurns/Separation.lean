import QuarterTurns.Move
import QuarterTurns.Symbol

/-! Simultaneous separation of a whole family of symbols on a bar
plane. Each copy can have its own clock and private alphabets. -/
namespace QuarterTurns.Symbol
open Function Read
variable {W V : Type} {J : V → Type}
    {D : ∀ v, W × W → J v → Type} {Y : V → W × W → Type}
    [∀ v i j, Nonempty (D v i j)]
    (S : W → ∀ v, J v)
    (c : ∀ v i, W → ((j : J v) → D v i j) → Y v i)
    (spec : ∀ v i w j, Uses (c v i w) j ↔ j = S w v)

def observation (k : ∀ v i j, D v i j) (w : W) : ∀ v i, Y v i :=
  fun v i => c v i w (k v i)

include spec

theorem simultaneous :
    ∃ k, ∀ u v, observation c k u = observation c k v → S u = S v := by
  choose k hk using (fun a => separate (fun w => S w a) (D a) (c a) (spec a))
  refine ⟨k,fun u v h => funext (fun a => hk a u v (fun i => ?_))⟩
  exact congrFun (congrFun h a) i

/-- Auxiliary seed outputs and any extra requirement on the tiling
(such as periodicity) pass through the same choice of input digits. -/
theorem plane {A : Type} (pos : Cell → W) (seed : Cell → A)
    (good : Set (Bool × Cell) → Prop)
    (planes : ∀ k, ∃ U, Respects (fun z => (seed z,observation c k (pos z))) U ∧ good U) :
    ∃ U, Respects (fun z => (seed z,S (pos z))) U ∧ good U := by
  obtain ⟨k,hk⟩ := simultaneous S c spec
  obtain ⟨U,hu,hg⟩ := planes k
  refine ⟨U,hu.factor ?_,hg⟩
  intro u v eq
  exact Prod.ext (Prod.mk.inj eq).1 (hk _ _ (Prod.mk.inj eq).2)

end QuarterTurns.Symbol
