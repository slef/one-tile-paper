import QuarterTurns.Enlarged
import QuarterTurns.Queries

/-! Connect the finite family to a single centrally symmetric tile.
The enlarged layer has the same target positions as the background
and the additional inputs are constant on each bar plane. -/
namespace QuarterTurns
open Function Layers Channel Bundle Read Lift Orbit

namespace Layers.Layer
variable {G P A B H : Type} [AddCommGroup G] [AddCommGroup P]
    (M : Layer (G × P) A (B × P) H)
    {w : B → G} {pos : A → Cell → G} {E : Set (G × P)}

theorem entry_iff (off : M.offset = offsets w 0)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    (base : Exact E (offsets w 0)) :
    Partition M.d (M.π ⁻¹' E) ↔ ∀ a, ∃ U, Respects (fun z => entry base (pos a z)) U := by
  have b : Exact E M.offset := off.symm ▸ base
  rw [M.bar_iff b]
  have eq (a x) : M.record b a x = Channel.record base (pos a x) := by
    symm
    apply (M.record_iff b _ _ _).mp
    rw [loc,off]
    exact (base _).exists.choose_spec
  apply forall_congr'
  intro a
  apply exists_congr
  intro U
  have same (x y) : M.record b a x = M.record b a y ↔
      entry base (pos a x) = entry base (pos a y) := by
    simp [entry,output,eq,Prod.ext_iff]
  exact ⟨fun h => h.factor (fun x y => (same x y).mp),
    fun h => h.factor (fun x y => (same x y).mpr)⟩

theorem input_stable [Nonempty A] [Fintype B] (off : M.offset = offsets w 0)
    {s : G ≃+ G} {t : P ≃+ P} (bg : M.turn = Prod.map s t) (h : M.Stable) :
    Injective w ∧ ShiftFamily.Stable w s := by
  have inj : Injective w := by
    intro x y he
    have e : M.offset (x,0) = M.offset (y,0) := by simp [off,offsets,he]
    exact (Prod.mk.inj (M.offset_injective e)).1
  obtain ⟨v,hv⟩ := h
  choose f hf using fun b : B => hv (b,0)
  have eq (b : B) : s (w b) = w (f b).1 + v.1 := by
    simpa [bg,off,offsets] using congrArg Prod.fst (hf b)
  have hi : Injective (fun b => (f b).1) := by
    intro x y he
    apply inj
    apply s.injective
    rw [eq,eq,show (f x).1 = (f y).1 from he]
  exact ⟨inj,v.1,Equiv.ofBijective _ hi.bijective_of_finite,eq⟩

theorem positive_modulus [Finite G] [Finite P] : 0 < M.m := by
  by_contra! h
  have hm := Nat.eq_zero_of_le_zero h
  have hi : Injective M.π := by
    intro x y e
    obtain ⟨v,hv⟩ := (M.same _ _).mp e
    simpa [hm] using hv
  have := Finite.of_injective _ hi
  exact not_finite Cell

end Layers.Layer

namespace Copies
variable {V A H C W D B Z : Type} {L : V → Type}
    [AddCommGroup W] [AddCommGroup D] [Nontrivial W]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] [Fintype B] [Fintype D]
    (F : ∀ i, Ordinary.Data (Alphabet L W i))
    (M : Layer (W × D) A (B × D) Z)
    (distinct : Distinct F) (fresh : M.m.Coprime (modulus F))
    (w : B → W) {s : W ≃+ W} {t : D ≃+ D} (prev : Idx V W → Idx V W)
    (ok : (∀ v, L v) → Prop) (T : H → Finset (W × D))
    (rule : C → Rule s t) (v : C → V) (target : ∀ g, L (v g))
    (pos : A → Cell → W)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map s t)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    [Nonempty B]

include inj rot cycle off bg loc in
theorem quotient :
    Labeled w s t ok T rule v target pos (fun _ _ => True) ↔
    ∃ E : Set (Ambient F W D),
      (∀ i k, Exact E (fun y : ↥(family F w prev ok T rule v target i) =>
        spin (enlarged F M distinct fresh).turn k y.val)) ∧
      Partition (enlarged F M distinct fresh).d ((enlarged F M distinct fresh).π ⁻¹' E) := by
  rw [compile F w prev ok T rule v target pos _ inj rot cycle,
    enlarged_turn F M distinct fresh bg]
  have iff (E : Set (Ambient F W D)) (b : Exact E (offsets (window F w) 0)) :=
    (enlarged F M distinct fresh).entry_iff (enlarged_offset F M distinct fresh off)
      (pos := fun a z => (pos a.1 z,a.2))
      (fun a => enlarged_target F M distinct fresh loc a.1 a.2) b
  constructor
  · rintro ⟨E,b,h,planes⟩
    refine ⟨E,h,(iff E b).mpr ?_⟩
    rintro ⟨a,p⟩
    exact (planes a p).imp (fun _ h => h.2)
  · rintro ⟨E,h,part⟩
    have b : Exact E (offsets (window F w) 0) :=
      Ordinary.of_image (Channel.injective (window_inj F inj) _) (h (.inl none) 0)
    exact ⟨E,b,h,fun a p => ((iff E b).mp part (a,p)).imp (fun _ u => ⟨trivial,u⟩)⟩

variable (valid : ∀ h, (T h).Nonempty)

include inj rot cycle off bg loc valid in
theorem numerical {deck : Certificate.Deck}
    (hm : 0 < M.m)
    (lists : Numerical.Lists (enlarged F M distinct fresh) deck
      (family F w prev ok T rule v target)) :
    let N := enlarged F M distinct fresh
    Numerical.Problem (N.m,N.d,deck) ↔ Labeled w s t ok T rule v target pos (fun _ _ => True) := by
  have posM : 0 < (enlarged F M distinct fresh).m := Nat.mul_pos hm (layer F distinct).pos
  have rows := nonempty F w prev ok T rule v target valid
  apply (Numerical.legal_iff _ (lists.legal posM rows)).symm.trans
  exact (lists.correct posM rows).trans
    (quotient F M distinct fresh w prev ok T rule v target pos inj rot cycle off bg loc).symm

include inj rot cycle off bg loc valid in
theorem program {X : Type} [Primcodable X] {P : Queries.Program X} {x : X}
    (desc : P.Describes x (enlarged F M distinct fresh) (family F w prev ok T rule v target)) :
    Tiles (P.tile x) ↔ Labeled w s t ok T rule v target pos (fun _ _ => True) :=
  (desc.correct (nonempty _ _ _ _ _ _ _ _ valid)).trans
    (quotient F M distinct fresh w prev ok T rule v target pos inj rot cycle off bg loc).symm

variable [Finite H] [Finite C]

noncomputable def batch (valid : ∀ h, (T h).Nonempty) : Batch where
  G := Ambient F W D
  π := (enlarged F M distinct fresh).π
  surj := (enlarged F M distinct fresh).onto
  ρ := (enlarged F M distinct fresh).turn
  compat := (enlarged F M distinct fresh).commutes
  I := Index F prev ok rule v target H
  finiteI := @Fintype.ofFinite _ (index_finite F prev ok rule v target)
  first := .inl none
  test := family F w prev ok T rule v target
  nonempty := nonempty F w prev ok T rule v target valid
  d := (enlarged F M distinct fresh).d
  positive := by exact_mod_cast (enlarged F M distinct fresh).pos

include inj rot cycle off bg loc in
theorem one_tile :
    Tiles (batch F M distinct fresh w prev ok T rule v target valid).plan.tile ↔
      Labeled w s t ok T rule v target pos (fun _ _ => True) :=
  (batch F M distinct fresh w prev ok T rule v target valid).correct.trans
    (quotient F M distinct fresh w prev ok T rule v target pos inj rot cycle off bg loc).symm

include off bg loc valid in
theorem combine [Nonempty A] (stable : M.Stable) :
    ∃ T' : Shape, T' ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ T' ↔ x ∈ T') ∧
      (Tiles T' ↔ Labeled w s t ok T rule v target pos (fun _ _ => True)) := by
  obtain ⟨inj,rot⟩ := M.input_stable off bg stable
  obtain ⟨data,diff,cop⟩ := Bundle.supply (J := Alphabet L W) M.m M.positive_modulus
  obtain ⟨f,hf⟩ := Bundle.cycle (ι := Idx V W)
  let b := batch data M diff cop w f ok T rule v target valid
  exact ⟨b.plan.tile,b.nonempty_tile,b.plan.central_tile,
    one_tile data M diff cop w f ok T rule v target pos inj rot hf off bg loc valid⟩

end Copies
end QuarterTurns
