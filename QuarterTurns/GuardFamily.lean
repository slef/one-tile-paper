import QuarterTurns.GuardSeed

/-! The finite offset family of a guarded conditional seed restriction.
The first five components enforce independence, the last is the cycle. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle
variable {W D B K L Q ι : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    [AddCommGroup Q] {s : W ≃+ W} {t : D ≃+ D} (r : Lines s K) (u : Lines s L)
    (q : View t Q) (F : ∀ i, Ordinary.Data (J i)) (i j : ι) (tag : J j)
    [DecidableEq ι] [∀ i, DecidableEq (J i)]
    {w : B → W} {E : Set (Ambient F W D)}
    (e : Exact E (offsets (window F w) 0))

abbrev SeedIndex (K L Q : Type) :=
  (Bool × L) ⊕ (Bool × K) ⊕ (Bool × L) ⊕ (Bool × K) ⊕ Ports F ⊕
    Three.Id (F i).Tone (F j).Tone Q K ((F j).Digit tag) L

variable [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)] [Fintype Q]

noncomputable def seedTests (w : B → W) :
    SeedIndex F i j tag K L Q → Finset (Ambient F W D)
  | .inl x => ShiftFamily.test (window F w) (Gate.lock (tone F D i) (bothDirs u F)) x
  | .inr (.inl x) => ShiftFamily.test (window F w) (Gate.lock (tone F D j) (bothDirs r F)) x
  | .inr (.inr (.inl x)) => ShiftFamily.test (window F w) (Gate.lock (tone F D j) (bothDirs u F)) x
  | .inr (.inr (.inr (.inl x))) => ShiftFamily.test (window F w)
      (Gate.lock (background q F).read (bothDirs r F)) x
  | .inr (.inr (.inr (.inr (.inl x)))) => ShiftFamily.test (window F w)
      (Gate.lock (background q F).read (fun p : Ports F => ((0 : W),p))) x
  | .inr (.inr (.inr (.inr (.inr x)))) => ShiftFamily.test (window F w)
      (Three.shifts (observe F t i) (observe F t j) (background q F)
        (extend r F) (digit F j tag s) (extend u F)) x

omit [Fintype Q] in
theorem seed_nonempty [Nonempty B] (w : B → W) (x) :
    (seedTests r u q F i j tag w x).Nonempty := by
  rcases x with _|_|_|_|_|_ <;> exact Ordinary.imageOf_nonempty _

variable (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (diff : i ≠ j) (onto : Surjective q.read)

omit [Fintype Q] [Fintype D] [Fintype B] [Fintype ι] [∀ i, Fintype (J i)]
    [DecidableEq ι] [∀ i, DecidableEq (J i)] in
include onto in
theorem bg_onto : Surjective (background q F).read := by
  intro x
  obtain ⟨d,rfl⟩ := onto x
  exact ⟨(d,0),rfl⟩

omit [Fintype Q] in
include inj rot onto in
theorem seed_fixed :
    ShiftFamily.Pass (window F w) (σ F s) (τ F t)
      (Gate.lock (background q F).read (bothDirs r F)) E ↔
      ∀ b, Fixed (background q F) (extend r F) e b := by
  rw [Gate.locked _ _ e (window_inj F inj) (stable F rot) (bg_onto q F onto)
    (fun p => by rw [(background q F).commute,(background q F).turn.map_eq_zero_iff])
    (fun x => ⟨(!x.1,r.next x.1 x.2),(extend r F).turn _ _⟩)]
  exact ⟨fun h b z k => h z (b,k),fun h z p => h p.1 z p.2⟩

omit [Fintype Q] in
include inj rot onto in
theorem seed_ports :
    ShiftFamily.Pass (window F w) (σ F s) (τ F t)
      (Gate.lock (background q F).read (fun p : Ports F => ((0 : W),p))) E ↔
      ∀ x p, (background q F).read (output e (x,p)) = (background q F).read (output e (x,0)) := by
  rw [Gate.locked (background q F).read (fun p : Ports F => ((0 : W),p)) e (window_inj F inj) (stable F rot) (bg_onto q F onto)
    (fun p => by rw [(background q F).commute,(background q F).turn.map_eq_zero_iff])
    (fun p => ⟨(σ F s (0,p)).2,Prod.ext (map_zero s) rfl⟩)]
  constructor
  · intro h x p
    simpa using (h (x,p) p).symm
  · rintro h ⟨x,p⟩ y
    simpa using (h x (p-y)).trans (h x p).symm

include inj rot diff onto in
theorem seed_checks {c : W → Colors F} (read : Reads F e c) :
    (∀ x k, Exact E (fun y : ↥(seedTests r u q F i j tag w x) => Orbit.spin (Prod.map (σ F s) (τ F t)) k y.val)) ↔
      Isolated r u q F i j e ∧ Blocked r u q F i j tag e c := by
  have eq (iso : Isolated r u q F i j e) :=
    Three.local_iff (observe F t i) (observe F t j) (background q F)
      (extend r F) (digit F j tag s) (extend u F) e (window_inj F inj) (stable F rot)
      (triple_onto q F i j diff onto) _ (fun _ => Rule.varied F j tag c) _
      (location r u q F i j tag e diff read iso)
  constructor
  · intro h
    have iso : Isolated r u q F i j e :=
      ⟨(locked u F i inj rot t e).mp (fun x => h (.inl x)),
       (locked r F j inj rot t e).mp (fun x => h (.inr (.inl x))),
       (locked u F j inj rot t e).mp (fun x => h (.inr (.inr (.inl x)))),
       (seed_fixed r q F e inj rot onto).mp (fun x => h (.inr (.inr (.inr (.inl x))))),
       (seed_ports q F e inj rot onto).mp (fun x => h (.inr (.inr (.inr (.inr (.inl x))))))⟩
    exact ⟨iso,(eq iso).mp (fun x => h (.inr (.inr (.inr (.inr (.inr x))))))⟩
  · rintro ⟨iso,no⟩ (x|x|x|x|x|x)
    · exact (locked u F i inj rot t e).mpr iso.1 x
    · exact (locked r F j inj rot t e).mpr iso.2.1 x
    · exact (locked u F j inj rot t e).mpr iso.2.2.1 x
    · exact (seed_fixed r q F e inj rot onto).mpr iso.2.2.2.1 x
    · exact (seed_ports q F e inj rot onto).mpr iso.2.2.2.2 x
    · exact (eq iso).mpr no x

end QuarterTurns.Guard

namespace QuarterTurns.Guard
open Function Copies
variable {V W D B K H Q : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup Q] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)]
    [Fintype B] [Nonempty B] [Fintype D] [Fintype Q]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    {w : B → W} {s : W ≃+ W} {t : D ≃+ D}
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (r : Lines s K) (u : Lines s H) (q : View t Q) (i j : V) (tag : L j)

def seedRequest : Request L W D :=
  fun a d => policy r u (fun x => a x i) (fun x => a x j) tag (q.read ∘ d)

noncomputable def seedConstraint [Finite K] [Finite H] (diff : i ≠ j) (onto : Surjective q.read) :
    Constraint F w s t (seedRequest r u q i j tag) where
  I := SeedIndex F (i,0,0) (j,0,0) tag K H Q
  finite := by unfold SeedIndex Three.Id; infer_instance
  test := seedTests r u q F (i,0,0) (j,0,0) tag w
  valid := seed_nonempty _ _ _ _ _ _ _ _
  sound := by
    have ne : (i,(0 : W),(0 : W)) ≠ (j,0,0) := fun e => diff (Prod.mk.inj e).1
    constructor
    · intro S base a h
      obtain ⟨c,read,iso,no⟩ := supply_seed r u q F (i,0,0) (j,0,0) tag base
        (fun x => duplicate W (a x)) h
      exact (seed_checks r u q F (i,0,0) (j,0,0) tag _ inj rot ne onto read).mpr ⟨iso,no⟩
    · intro E base a c read spec h p
      obtain ⟨iso,no⟩ := (seed_checks r u q F (i,0,0) (j,0,0) tag base inj rot ne onto read).mp h
      exact recover_seed r u q F (i,0,0) (j,0,0) tag base ne read
        (fun x => a x i) (fun x => a x j) (fun x => spec x (i,0,0))
        (fun x => spec x (j,0,0)) iso no p

end QuarterTurns.Guard
