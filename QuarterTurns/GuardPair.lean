import QuarterTurns.GuardLabels

/-! Rotated finite tests implementing a pair of directional constraints
on ordinary symbols, in the same ambient set as the seed tests. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle Orbit

variable {W D B K L ι : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    {s : W ≃+ W} {t : D ≃+ D} (r : Lines s K) (u : Lines s L)
    (F : ∀ i, Ordinary.Data (J i)) (i j : ι)
    [DecidableEq ι] [∀ i, DecidableEq (J i)] [Fintype B] [Fintype D]
    [Fintype ι] [∀ i, Fintype (J i)]

abbrev Tests (K L : Type) := (Bool × L) ⊕ (Bool × K) ⊕ Index (F i).Tone (F j).Tone K L

noncomputable def family (w : B → W) (t : D ≃+ D) :
    Tests F i j K L → Finset (Ambient F W D)
  | .inl x => ShiftFamily.test (window F w) (Gate.lock (tone F D i) (bothDirs u F)) x
  | .inr (.inl x) => ShiftFamily.test (window F w) (Gate.lock (tone F D j) (bothDirs r F)) x
  | .inr (.inr x) => ShiftFamily.test (window F w)
      (shifts (observe F t i) (observe F t j) (extend r F) (extend u F)) x

theorem nonempty [Nonempty B] (w : B → W) (t : D ≃+ D) (x) :
    (family r u F i j w t x).Nonempty := by
  rcases x with _|_|_ <;> exact Ordinary.imageOf_nonempty _

def Checks (w : B → W) (t : D ≃+ D) (E : Set (Ambient F W D)) :=
  ∀ x k, Exact E (fun y : ↥(family r u F i j w t x) => spin (Prod.map (σ F s) (τ F t)) k y.val)

variable {w : B → W} {E : Set (Ambient F W D)}
    (inj : Injective w) (rot : ShiftFamily.Stable w s) (diff : i ≠ j)

include inj rot diff in
theorem checks_iff (t : D ≃+ D) (base : Exact E (offsets (window F w) 0)) :
    Checks r u F i j w t E ↔
      Cross (observe F t i) (observe F t j) (extend r F) (extend u F) base ∧
      ∀ b z, ¬ (Frame.Active (signal (observe F t i) (extend r F) base b z) ∧
        Frame.Active (signal (observe F t j) (extend u F) base b z)) := by
  have eq := local_iff (observe F t i) (observe F t j) (extend r F) (extend u F)
    (window_inj F inj) (stable F rot) (onto_pair F i j t diff) base
  constructor
  · intro h
    have cross : Cross (observe F t i) (observe F t j) (extend r F) (extend u F) base :=
      fun b => ⟨(locked u F i inj rot t base).mp (fun p => h (.inl p)) b,
        (locked r F j inj rot t base).mp (fun p => h (.inr (.inl p))) b⟩
    exact ⟨cross,(eq cross).mp (fun p => h (.inr (.inr p)))⟩
  · rintro ⟨cross,h⟩ (x|x|x)
    · exact (locked u F i inj rot t base).mpr (fun b => (cross b).1) x
    · exact (locked r F j inj rot t base).mpr (fun b => (cross b).2) x
    · exact (eq cross).mpr h x

include inj rot diff in
theorem recover (base : Exact E (offsets (window F w) 0))
    {c : W → Colors F} (read : Reads F base c) (a : W → J i) (d : W → J j)
    (spec : ∀ x l, Symbol.Uses (c x i) l ↔ l = a x)
    (spec' : ∀ x l, Symbol.Uses (c x j) l ↔ l = d x)
    (h : Checks r u F i j w t E) : Pair r u a d := by
  obtain ⟨cross,no⟩ := (checks_iff r u F i j inj rot diff t base).mp h
  intro b x
  refine ⟨?_,?_,?_⟩
  · by_contra he
    obtain ⟨k,hk⟩ := vary u F i t base read a spec b x he
    let p : Ports F := update 0 i (0,k)
    exact (fixed_iff _ _ _ _).mp (cross b).1 ⟨(x,p),hk p (by simp [p])⟩
  · by_contra he
    obtain ⟨k,hk⟩ := vary r F j t base read d spec' b x he
    let p : Ports F := update 0 j (0,k)
    exact (fixed_iff _ _ _ _).mp (cross b).2 ⟨(x,p),hk p (by simp [p])⟩
  · by_contra! he
    obtain ⟨k,hk⟩ := vary r F i t base read a spec b x he.1
    obtain ⟨l,hl⟩ := vary u F j t base read d spec' b x he.2
    let p : Ports F := update (update 0 i (0,k)) j (0,l)
    exact no b (x,p) ⟨hk p (by simp [p,diff]),hl p (by simp [p])⟩

include inj rot diff in
theorem supply (t : D ≃+ D) {S : Set (W × D)} (base : Exact S (offsets w 0))
    (a : W → ∀ i, J i)
    (pair : Pair r u (fun x => a (origin base x) i) (fun x => a (origin base x) j)) :
    Checks r u F i j w t (Extension.attach S (replies F a)) := by
  let e := Bundle.basic F base (replies F a)
  have read (l : ι) (z : Inputs F W) : tone F D l (output e z) =
      Ordinary.colour (F l).slots (a (origin base z.1) l) (z.2 l).2 := by
    unfold e
    rw [Bundle.read]
    rfl
  have same {M : Type} (q : Lines s M) (l : ι) (b : Bool) (x : W)
      (h : Constant q (fun y => a (origin base y) l) b x) :=
    hold q F l t e (f := Ordinary.colour (F l).slots) (read l) b x h
  apply (checks_iff r u F i j inj rot diff t e).mpr
  constructor
  · intro b
    exact ⟨fun z => same u i b z.1 (pair b z.1).1 z.2,
      fun z => same r j b z.1 (pair b z.1).2.1 z.2⟩
  · rintro b ⟨x,p⟩ ⟨⟨k,l,ne⟩,⟨m,n,ne'⟩⟩
    rcases (pair b x).2.2 with h|h
    · exact ne ((same r i b x h p k).trans (same r i b x h p l).symm)
    · exact ne' ((same u j b x h p m).trans (same u j b x h p n).symm)

end QuarterTurns.Guard
