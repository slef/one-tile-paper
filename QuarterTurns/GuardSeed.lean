import QuarterTurns.GuardDigit

/-! Transfer a directional seed exclusion in both directions. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle
variable {W D B K L Q ι : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    [AddCommGroup Q] {s : W ≃+ W} {t : D ≃+ D} (r : Lines s K) (u : Lines s L)
    (q : View t Q) (F : ∀ i, Ordinary.Data (J i)) (i j : ι) (tag : J j)
    [DecidableEq ι] [∀ i, DecidableEq (J i)]
    {w : B → W} {E : Set (Ambient F W D)}
    (e : Exact E (offsets (window F w) 0))

def Blocked (c : W → Colors F) :=
  ∀ b z, ¬ (Frame.Active (signal (observe F t i) (extend r F) e b z) ∧
    Frame.Active (Rule.varied F j tag c z) ∧ Frame.Active (sample u q F e b z))

omit [∀ i, DecidableEq (J i)] in
theorem locked_label {c : W → Colors F} (read : Reads F e c)
    (a : W → J i) (spec : ∀ x l, Symbol.Uses (c x i) l ↔ l = a x)
    (b : Bool) (x : W) (fixed : Fixed (observe F t i) (extend r F) e b) :
    Constant r a b x := by
  by_contra he
  obtain ⟨k,hk⟩ := vary r F i t e read a spec b x he
  let p : Ports F := update 0 i (0,k)
  exact (fixed_iff _ _ _ _).mp fixed ⟨(x,p),hk p (by simp [p])⟩

theorem recover_seed (diff : i ≠ j) {c : W → Colors F} (read : Reads F e c)
    (a : W → J i) (d : W → J j)
    (spec : ∀ x l, Symbol.Uses (c x i) l ↔ l = a x)
    (spec' : ∀ x l, Symbol.Uses (c x j) l ↔ l = d x)
    (iso : Isolated r u q F i j e) (h : Blocked r u q F i j tag e c) (p : Ports F) :
    policy r u a d tag (q.read ∘ output (project F e p)) := by
  have eq (x : W) : q.read (output (project F e p) x) =
      (background q F).read (output e (x,0)) :=
    (congrArg q.read (congrArg Prod.snd (projected F e p x))).trans (iso.2.2.2.2 x p)
  intro b x
  refine ⟨locked_label u F i e read a spec b x (iso.1 b),
    locked_label r F j e read d spec' b x (iso.2.1 b),
    locked_label u F j e read d spec' b x (iso.2.2.1 b),?_,?_⟩
  · intro k
    simp only [comp_apply,eq]
    simpa only [signal,extend,Prod.mk_sub_mk,sub_zero] using iso.2.2.2.1 b (x,0) k
  · intro ne hit l
    obtain ⟨k,hk⟩ := vary r F i t e read a spec b x ne
    obtain ⟨m,hm⟩ := (Rule.uses F j tag c x).mp ((spec' x tag).mpr hit.symm)
    let z : Ports F := update m i (0,k)
    have hz : Rule.varied F j tag c (x,z) = Rule.varied F j tag c (x,m) := by
      funext y
      simp [Rule.varied,z,diff.symm]
    have no := h b (x,z)
    rw [hz] at no
    obtain ⟨l',hl⟩ := u.origin b
    by_contra bad
    apply no
    refine ⟨hk z (by simp [z]),hm,l,l',?_⟩
    simpa only [comp_apply,eq,sample,hl,sub_zero] using bad

theorem supply_seed {S : Set (W × D)} (base : Exact S (offsets w 0))
    (a : W → ∀ i, J i)
    (h : policy r u (fun x => a (origin base x) i) (fun x => a (origin base x) j)
      tag (q.read ∘ output base)) :
    let b := Bundle.basic F base (replies F a)
    ∃ c : W → Colors F, Reads F b c ∧ Isolated r u q F i j b ∧ Blocked r u q F i j tag b c := by
  let b := Bundle.basic F base (replies F a)
  let c : W → Colors F := fun x l k => Ordinary.colour (F l).slots (a (origin base x) l) k
  have read : Reads F b c := by
    intro z l
    unfold b
    rw [Bundle.read]
    rfl
  have eq (x : W) (p : Ports F) : (background q F).read (output b (x,p)) =
      q.read (output base x) := by
    unfold b
    rw [Bundle.read]
    rfl
  have same {M : Type} (v : Lines s M) (l : ι) (o : Bool) (x : W)
      (fixed : Constant v (fun y => a (origin base y) l) o x) :=
    hold v F l t b (a := fun y => a (origin base y) l)
      (f := Ordinary.colour (F l).slots) (fun z => read z l) o x fixed
  refine ⟨c,read,⟨fun o z => same u i o z.1 (h o z.1).1 z.2,
    fun o z => same r j o z.1 (h o z.1).2.1 z.2,
    fun o z => same u j o z.1 (h o z.1).2.2.1 z.2,?_,?_⟩,?_⟩
  · rintro o ⟨x,p⟩ k
    change (background q F).read (output b (x-r.dir o k,p-0)) = _
    rw [eq,eq]
    exact (h o x).2.2.2.1 k
  · intro x p; rw [eq,eq]
  · rintro o ⟨x,p⟩ ⟨⟨k,l,ne⟩,active,m,n,nd⟩
    have varies : ¬ Constant r (fun y => a (origin base y) i) o x := by
      intro con
      exact ne ((same r i o x con p k).trans (same r i o x con p l).symm)
    have use := (Rule.uses F j tag c x).mpr ⟨p,active⟩
    have hit : tag = a (origin base x) j := ((F j).label_iff _ _).mp use
    have fixed := (h o x).2.2.2.2 varies hit.symm
    apply nd
    simp only [sample,eq]
    exact (fixed m).trans (fixed n).symm

end QuarterTurns.Guard
