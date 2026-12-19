import QuarterTurns.Dummy

/-! A guard on ordinary symbols can be compiled using just one copy
of each of the two variables. The private digits of those copies can
be chosen independently at any common target. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle

variable {W D B K L X Y : Type} [AddCommGroup W] [AddCommGroup D]
    {s : W ≃+ W} {t : D ≃+ D} (r : Lines s K) (u : Lines s L)

def Constant (a : W → X) (b : Bool) (x : W) := ∀ k, a (x-r.dir b k) = a x

def Pair (a : W → X) (d : W → Y) :=
  ∀ b x, Constant u a b x ∧ Constant r d b x ∧ (Constant r a b x ∨ Constant u d b x)

theorem Pair.enforce {a : W → X} {d : W → Y} (pair : Pair r u a d)
    {b : Bool} (live : ∃ x, ¬Constant r a b x)
    (apart : ∀ x y, ∃ z, (Constant r a b z → Constant r a b x) ∧
      (Constant u d b z → Constant u d b y)) : ∀ y, Constant u d b y := by
  obtain ⟨x,ne⟩ := live
  intro y
  obtain ⟨z,l,h⟩ := apart x y
  exact h ((pair b z).2.2.resolve_left (fun p => ne (l p)))

variable {ι : Type} {J : ι → Type} (F : ∀ i, Ordinary.Data (J i))

def extend : Lines (σ F s) K where
  dir b k := (r.dir b k,0)
  next := r.next
  turn b k := Prod.ext (r.turn b k) (map_zero (AddEquiv.piCongrRight (fun i => (F i).input)))
  origin b := by obtain ⟨k,e⟩ := r.origin b; exact ⟨k,Prod.ext e rfl⟩

def observe (t : D ≃+ D) (i : ι) : View (τ F t) (F i).Tone where
  read := tone F D i
  turn := (F i).tones
  commute _ := rfl

variable (i j : ι) [DecidableEq ι]

theorem onto_pair (t : D ≃+ D) (diff : i ≠ j) :
    Surjective (joint (observe F t i) (observe F t j)) := by
  rintro ⟨x,y⟩
  let p : Ports F := update (update 0 i (x,0)) j (y,0)
  refine ⟨(0,p),Prod.ext ?_ ?_⟩
  · change (p i).1 = x
    simp [p,diff]
  · change (p j).1 = y
    simp [p]

def bothDirs (p : Bool × K) := (extend r F).dir p.1 p.2

variable {w : B → W} {E : Set (Ambient F W D)}
    [∀ i, DecidableEq (J i)] [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)]
    (inj : Injective w) (rot : ShiftFamily.Stable w s)

include inj rot in
theorem locked (t : D ≃+ D) (base : Exact E (offsets (window F w) 0)) :
    ShiftFamily.Pass (window F w) (σ F s) (τ F t)
      (Gate.lock (tone F D i) (bothDirs r F)) E ↔
      ∀ b, Fixed (observe F t i) (extend r F) base b := by
  rw [Gate.locked _ _ base (window_inj F inj) (stable F rot) (tone_onto F i)
    (fun p => (F i).tones.map_eq_zero_iff)
    (fun x => ⟨(!x.1,r.next x.1 x.2),(extend r F).turn _ _⟩)]
  exact ⟨fun h b z k => h z (b,k),fun h z p => h p.1 z p.2⟩

omit [∀ i, DecidableEq (J i)] [DecidableEq ι] [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)] in
theorem vary (t : D ≃+ D) (base : Exact E (offsets (window F w) 0))
    {c : W → Colors F} (read : Reads F base c) (a : W → J i)
    (spec : ∀ x l, Symbol.Uses (c x i) l ↔ l = a x)
    (b : Bool) (x : W) (ne : ¬ Constant r a b x) :
    ∃ k : (F i).Key, ∀ p : Ports F, (p i).2 = k →
      Frame.Active (signal (observe F t i) (extend r F) base b (x,p)) := by
  unfold Constant at ne
  obtain ⟨l,hl⟩ := not_forall.mp ne
  have diff : c (x-r.dir b l) i ≠ c x i := by
    intro eq
    have e := (spec (x-r.dir b l) _).mpr rfl
    rw [eq] at e
    exact hl ((spec x _).mp e)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp diff
  obtain ⟨m,hm⟩ := r.origin b
  refine ⟨k,fun p hp => ⟨l,m,?_⟩⟩
  simp only [signal,observe,read _ i,extend,Prod.fst_sub,Prod.snd_sub,sub_zero,hm,hp]
  exact hk

omit [∀ i, DecidableEq (J i)] [DecidableEq ι] [Fintype B] [Fintype D] [Fintype ι] [∀ i, Fintype (J i)] in
theorem hold (t : D ≃+ D) (base : Exact E (offsets (window F w) 0))
    {a : W → J i} {f : J i → (F i).Key → (F i).Tone}
    (read : ∀ z, tone F D i (output base z) = f (a z.1) (z.2 i).2)
    (b : Bool) (x : W) (h : Constant r a b x) (p : Ports F) (k : K) :
    signal (observe F t i) (extend r F) base b (x,p) k =
      (observe F t i).read (output base (x,p)) := by
  simp only [signal,observe,read,extend,Prod.fst_sub,Prod.snd_sub,sub_zero,h k]

end QuarterTurns.Guard
