import QuarterTurns.Routing
import QuarterTurns.BarVertex

/-! One Boolean wire per selector, window, or mixed coordinate test.
The test end sees only its local bit and seed outputs. -/
namespace QuarterTurns.Circuit
open Coordinates Read QuarterTurns.Order
variable {N p q : ℕ}

abbrev Ask (N p : ℕ) := ZMod p ⊕ ZMod p ⊕ ZMod N
abbrev Answers (N p : ℕ) := Ask N p → ℤ → Prop

def Check (q : ℕ) (u : Answers N p) :=
  (∀ h, ∃ (K A : Type) (f : ZMod p → K → A),
    (∃ i, Frame.Active (f i)) ∧ (∀ i : ℤ, Frame.Active (f i) → u (.inl h) i) ∧
    ∀ k, ∃ U, Respects (fun z : Cell => (u (.inl h) z.1,f z.1 k)) U) ∧
  (∀ h, Probe.Test q (u (.inr (.inl h)))) ∧
  (∀ h, Probe.Test q (u (.inr (.inr h))))

variable [Fact p.Prime] [NeZero N] (X : ZMod N → ZMod N) (P : ZMod p → ZMod p)

def ask : Answers N p
  | .inl h => fun i => P i = h
  | .inr (.inl h) => fun i => Member h (P i)
  | .inr (.inr h) => pins P X h

theorem canonical (hp : 3 < p) (a : Ready p) (b : Ready q) :
    Check q (ask (id : ZMod N → ZMod N) (@id (ZMod p))) := by
  refine ⟨?_,fun h => b.run (Triples.interval hp.le h),
    fun t => b.run (Triples.marked_interval hp.le t)⟩
  intro h
  obtain ⟨K,A,f,active,eq,tile⟩ := a.hit h
  exact ⟨K,A,f,active,fun i => eq i,tile⟩

omit [NeZero N] in
theorem check_axis (h : Check q (ask X P)) : Axis p q X := by
  refine ⟨P,?_,h.2⟩
  intro t
  obtain ⟨K,A,f,active,eq,tile⟩ := h.1 t
  refine ⟨K,A,f,active,?_,tile⟩
  intro i
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective i
  exact eq x

end QuarterTurns.Circuit
