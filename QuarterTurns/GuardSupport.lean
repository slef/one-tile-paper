import QuarterTurns.Chosen

/-! Disjoint supports let one frame witness enforce every directional
dependency, even at targets other than the witness. -/
namespace QuarterTurns.Guard
open Function Copies Channel Bundle Lift
variable {W D B V K H X Y Q A C : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup X] [AddCommGroup Y]
    {w : B → W} {s : W ≃+ W} {t : D ≃+ D}
    (r : Lines s K) (u : Lines s H)

def Factors (f : W →+ X) (a : W → A) := ∀ x y, f x = f y → a x = a y

theorem Factors.same {f : W →+ X} {a : W → A} (h : Factors f a)
    {x y : W} (e : f x = f y) (b : Bool) :
    Constant r a b x ↔ Constant r a b y := by
  apply forall_congr'
  intro k
  rw [h x y e,h (x-r.dir b k) (y-r.dir b k) (by rw [map_sub,map_sub,e])]

def kernel (f : W →+ X) (closed : ∀ z, f z = 0 → f (s z) = 0) : Lines s ↥f.ker where
  dir _ z := z.val
  next _ z := ⟨s z.val,closed z.val z.property⟩
  turn _ _ := rfl
  origin _ := ⟨0,rfl⟩

theorem kernel_iff (f : W →+ X) (closed : ∀ z, f z = 0 → f (s z) = 0) (a : W → A) :
    (∀ b x, Constant (kernel f closed) a b x) ↔ Factors f a := by
  constructor
  · intro h x y e
    have hz : f (y-x) = 0 := by rw [map_sub,e,sub_self]
    have eq := h false y ⟨y-x,hz⟩
    change a (y-(y-x)) = a y at eq
    simpa using eq
  · exact fun h _ x k => h _ _ (by
      rw [map_sub,show f ((kernel f closed).dir _ k) = 0 from k.property,sub_zero])

variable {left : W →+ X} {right : W →+ Y} {a : W → A} {d : W → C}
    {data : W → Q} {tag : C}

theorem Pair.forces (h : Pair r u a d) (live : ∃ x, ¬Constant r a false x)
    (split : Surjective (left.prod right)) (ha : Factors left a) (hd : Factors right d) :
    ∀ x, Constant u d false x := by
  apply Pair.enforce r u h live
  intro x y
  obtain ⟨z,e⟩ := split (left x,right y)
  obtain ⟨l,g⟩ := Prod.mk.inj e
  exact ⟨z,(ha.same r l false).mp,(hd.same u g false).mp⟩

theorem policy.forces (h : policy r u a d tag data) (live : ∃ x, ¬Constant r a false x)
    (split : Surjective (left.prod right)) (ha : Factors left a) (hd : Factors right d)
    (hy : Factors right data) (x : W) (hit : d x = tag) :
    Constant u data false x := by
  obtain ⟨y,no⟩ := live
  obtain ⟨z,e⟩ := split (left y,right x)
  obtain ⟨l,g⟩ := Prod.mk.inj e
  exact (hy.same u g false).mp ((h false z).2.2.2.2 (mt (ha.same r l false).mp no)
    ((hd z x g).trans hit))

theorem Pair.realize (quiet : ∀ x, Constant r a true x) (wanted : ∀ x, Constant u d false x)
    (guard : ∀ b x, Constant u a b x) (rest : ∀ b x, Constant r d b x) :
    Pair r u a d := by
  intro b x
  exact ⟨guard b x,rest b x,by cases b; exact .inr (wanted x); exact .inl (quiet x)⟩

theorem policy.realize (quiet : ∀ x, Constant r a true x)
    (wanted : ∀ x, d x = tag → Constant u data false x)
    (guard : ∀ b x, Constant u a b x) (rest : ∀ b x, Constant r d b x)
    (label : ∀ b x, Constant u d b x) (seed : ∀ b x, Constant r data b x) :
    policy r u a d tag data := by
  intro b x
  refine ⟨guard b x,rest b x,label b x,seed b x,?_⟩
  intro ne
  cases b
  · exact wanted x
  · exact (ne (quiet x)).elim

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Nonempty B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i)) (t : D ≃+ D)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)

noncomputable def supportConstraint (f : W →+ X)
    (closed : ∀ z, f z = 0 → f (s z) = 0) (i : V) :
    Constraint F w s t (fun a _ => Factors f (fun x => a x i)) := by
  have eq : (fun a _ => Factors f (fun x => a x i) : Request L W D) =
      lockRequest (kernel f closed) i L D := by
    funext a _
    exact propext (kernel_iff f closed _).symm
  rw [eq]
  exact lockConstraint F t inj rot (kernel f closed) i

end QuarterTurns.Guard
