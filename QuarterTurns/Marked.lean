import QuarterTurns.Constraint
import QuarterTurns.Orient

/-! Transporting properties of the decoded symbols without introducing
a test for the property. Used to select a common orientation. -/
namespace QuarterTurns.Copies
open Function Channel Lift Bundle

theorem uses_turn {J Y : Type} {K : J → Type} (f : (∀ j, K j) → Y)
    (u : ∀ j, Equiv.Perm (K j)) (v : Equiv.Perm Y) (l : J) :
    Symbol.Uses (fun k => v (f (fun j => u j (k j)))) l ↔ Symbol.Uses f l := by
  constructor
  · rintro ⟨x,y,h,ne⟩
    exact ⟨_,_,fun j e => congrArg (u j) (h j e),fun eq => ne (congrArg v eq)⟩
  · rintro ⟨x,y,h,ne⟩
    refine ⟨fun j => (u j).symm (x j),fun j => (u j).symm (y j),
      fun j e => congrArg (u j).symm (h j e),?_⟩
    simpa using ne

variable {V W D B : Type} {L : V → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (w : B → W) {s : W ≃+ W} {t : D ≃+ D} {E : Set (Ambient F W D)}
    (P : (W → ∀ v, L v) → Prop)

def Marked (E : Set (Ambient F W D)) :=
  ∃ (e : Exact E (offsets (window F w) 0)) (a : W → ∀ v, L v) (c : W → Colors F),
    Reads F e c ∧ (∀ x i l, Symbol.Uses (c x i) l ↔ l = a x i.1) ∧ P a

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)]
    {req : Request L W D} (R : Constraint F w s t req)

omit [Fintype W] [Fintype V] [∀ v, Fintype (L v)] in
theorem marked_implements :
    Implements F w (fun a y => req a y ∧ P a)
      (fun E => Accepts F R.test s t E ∧ Marked F w P E) := by
  constructor
  · intro S base a h
    let lab := fun x => duplicate W (a x)
    refine ⟨R.sound.supply base a h.1,Bundle.basic F base (replies F lab),
      fun x => a (origin base x),
      fun x i => Ordinary.colour (F i).slots (a (origin base x) i.1),?_,?_,h.2⟩
    · intro z i
      rw [Bundle.read]
      rfl
    · exact fun x i l => (F i).label_iff _ l
  · rintro E e a c read spec ⟨pass,_,d,g,hg,hs,h⟩ p
    have eq (x : W) (i : Idx V W) : c x i = g x i := by
      funext k
      let z : Ports F := update 0 i (0,k)
      have t := (read (x,z) i).symm.trans (hg (x,z) i)
      simpa [z] using t
    have ea : a = d := by
      funext x v
      let i : Idx V W := (v,0,0)
      have use := (spec x i _).mpr rfl
      rw [eq] at use
      exact (hs x i _).mp use
    exact ⟨R.sound.recover e a c read spec pass p,ea.symm ▸ h⟩

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] in
theorem turn_marked {v : W} {f : Equiv.Perm B} (rot : ∀ b, s (w b) = w (f b) + v)
    (Q : (W → ∀ v, L v) → Prop) (transfer : ∀ a, P a → Q (fun x => a (s x-v)))
    (h : Marked F w P E)
    (e' : Exact (Prod.map (σ F s) (τ F t) ⁻¹' E) (offsets (window F w) 0)) :
    Marked F w Q (Prod.map (σ F s) (τ F t) ⁻¹' E) := by
  obtain ⟨e,a,c,read,spec,p⟩ := h
  let c' : W → Colors F := fun x i k => (F i).tones.symm (c (s x-v) i ((F i).keys k))
  refine ⟨e',_,c',?_,?_,transfer a p⟩
  · intro z i
    have win (b) : σ F s (window F w b) = window F w (f b) + (v,0) :=
      Prod.ext (rot b) ((map_zero (AddEquiv.piCongrRight (fun i => (F i).input))).trans (zero_add _).symm)
    have eq := Guard.rotated_output e e' win z
    apply (F i).tones.injective
    rw [show (F i).tones (c' z.1 i (z.2 i).2) = c (s z.1-v) i ((F i).keys (z.2 i).2)
      from (F i).tones.apply_symm_apply _]
    have he := (congrArg (tone F D i) eq).trans (read _ i)
    simp only [Prod.snd_sub,sub_zero] at he
    exact he
  · intro x i l
    exact (uses_turn (c (s x-v) i) (fun j => ((F i).coord j).toEquiv)
      (F i).tones.symm.toEquiv l).trans (spec _ _ _)

end QuarterTurns.Copies
