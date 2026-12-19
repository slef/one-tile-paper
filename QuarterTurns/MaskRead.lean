import QuarterTurns.MaskAttach

/-! Read back the symbols while retaining the actual quotient plane
from which each one was read. The separate copies let a single choice
of their input digits distinguish every ordinary symbol at once. -/
namespace QuarterTurns.Copies
open Function Layers Channel Bundle Read Lift Orbit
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
    (pos : A → Cell → W) {req : Request L W D} (R : Constraint F w s t req)
    (inj : Injective w) (rot : ShiftFamily.Stable w s)
    (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map s t)
    (loc : ∀ a x, M.target a + M.π ((M.d : ℤ) • x) = (pos a x,0))
    [Nonempty B]

section
variable {G I J K X : Type} [AddCommGroup G]
def Follows (N : Layer G I J K) (E : Set G) (pos : A → Cell → W) (a : W → X) :=
  ∃ b : Exact E N.offset, ∀ i, ∃ j, ∀ z t,
    N.record b j z = N.record b j t → a (pos i z) = a (pos i t)
end

def Trials (E : Set (Ambient F W D)) :=
  ∀ i k, Exact E (fun y : ↥(together F w prev ok T rule v target R.test i) =>
    spin (enlarged F M distinct fresh).turn k y.val)

variable {E : Set (Ambient F W D)}
include inj rot cycle off bg loc in
omit [Nonempty B] in
theorem follow_mark (pass : Trials F M distinct fresh w prev ok T rule v target R E) :
    Marked F w (Follows (enlarged F M distinct fresh) E pos (X := ∀ j, L j)) E := by
  let N := enlarged F M distinct fresh
  unfold Trials at pass
  rw [enlarged_turn F M distinct fresh bg] at pass
  obtain ⟨base,ordinary⟩ := (checks_iff F w prev (legal ok) s t inj rot E).mp
    (fun x => pass (.inl (.inl x)))
  obtain ⟨a,p,c,_,hc,spec,sep⟩ := separate F prev ok inj rot cycle base ordinary
  have o := enlarged_offset F M distinct fresh off
  have b : Exact E N.offset := o.symm ▸ base
  refine ⟨base,a,c,hc,spec,b,fun i => ⟨(i,p),?_⟩⟩
  intro z t eq
  have e := (N.reads_entry o (pos := fun a z => (pos a.1 z,a.2))
    (fun a => enlarged_target F M distinct fresh loc a.1 a.2) base b (i,p) z t).mp eq
  exact sep _ _ (congrArg Prod.snd e)

include inj rot cycle off bg loc in
theorem follow_read (P : (W → ∀ j, L j) → Prop)
    (pass : Trials F M distinct fresh w prev ok T rule v target R E)
    (part : Partition (enlarged F M distinct fresh).d ((enlarged F M distinct fresh).π ⁻¹' E))
    (flag : Marked F w P E) :
    Constrained w s t ok T rule v target pos (fun _ _ => True)
      (fun a y => req a y ∧ P a ∧ Follows (enlarged F M distinct fresh) E pos a) := by
  let Q := fun a : W → ∀ j, L j => P a ∧ Follows (enlarged F M distinct fresh) E pos a
  apply (track F w M distinct fresh prev ok T rule v target pos R inj rot cycle off bg loc
    _ _ (marked_implements F w Q R)).mpr
  obtain ⟨base,a,c,hc,spec,h⟩ :=
    follow_mark F M distinct fresh w prev ok T rule v target pos R inj rot cycle off bg loc pass
  refine ⟨E,pass,⟨base,a,c,hc,spec,?_,h⟩,part⟩
  unfold Trials at pass
  rw [enlarged_turn F M distinct fresh bg] at pass
  exact ((marked_implements F w P R).recover base a c hc spec
    ⟨fun j => pass (.inr j),flag⟩ 0).2

open Guard

section
variable {G I J K X : Type} [AddCommGroup G]
def FollowsEither (N : Layer G I J K) (E : Set G) (pos : A → Cell → W) (a : W → X) :=
  Follows N E pos a ∨ Follows N (N.turn ⁻¹' E) pos a
end

variable {m : ℕ} (e : Eigen.Data m) (inc : Sq m →+ W)
    (turn : ∀ p : Sq m, s (inc p) = inc (e.i*p.1,-e.i*p.2)) (i : V)
    (force : Forced w ok T rule v target inc i)

include inj rot cycle off bg loc force in
theorem oriented_read (pass : Trials F M distinct fresh w prev ok T rule v target R E)
    (part : Partition (enlarged F M distinct fresh).d ((enlarged F M distinct fresh).π ⁻¹' E)) :
    Constrained w s t ok T rule v target pos (fun _ _ => True)
      (fun a y => req a y ∧
        (∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) false x) ∧
        FollowsEither (enlarged F M distinct fresh) E pos a) := by
  let N := enlarged F M distinct fresh
  let live := fun (b : Bool) (a : W → ∀ v, L v) =>
    ∃ x, ¬ Constant (diagonal e inc turn) (fun z => a z i) b x
  have tr := track F w M distinct fresh prev ok T rule v target pos R inj rot cycle off bg loc
  have mark := follow_mark F M distinct fresh w prev ok T rule v target pos R
    inj rot cycle off bg loc pass
  obtain ⟨q,g,c,hc,spec,dep⟩ := mark
  obtain ⟨S,base,a,tests,points,rules,⟨need,eq⟩,planes⟩ :=
    (tr _ _ (marked_implements F w (· = g) R)).mpr
      ⟨E,pass,⟨q,g,c,hc,spec,rfl⟩,part⟩
  by_cases yes : live false g
  · exact ⟨S,base,a,tests,points,rules,⟨need,eq.symm ▸ yes,Or.inl (eq.symm ▸ dep)⟩,planes⟩
  obtain ⟨x,p,ne⟩ := force base a tests points rules
  change (fun u => a (origin base u)) (x-inc p) i ≠ (fun u => a (origin base u)) x i at ne
  rw [eq] at ne
  have alt : live true g := by
    obtain ⟨k,l,rfl⟩ := span e p
    have same : Constant (diagonal e inc turn) (fun z => g z i) false x :=
      by_contra fun no => yes ⟨x,no⟩
    refine ⟨x - inc (k,k),fun fixed => ne ?_⟩
    rw [map_add,← sub_sub]
    exact (fixed l).trans (same k)
  have next : Trials F M distinct fresh w prev ok T rule v target R (N.turn ⁻¹' E) :=
    fun j => Rotation.rotate_exact N (pass j)
  have bars : Partition N.d (N.π ⁻¹' (N.turn ⁻¹' E)) := by
    rw [Rotation.preimage]; exact Rotation.partition part
  have flag : Marked F w (live false) (N.turn ⁻¹' E) := by
    obtain ⟨z,f,hf⟩ := rot
    have other : Exact (N.turn ⁻¹' E) (offsets (window F w) 0) :=
      Ordinary.of_image (Channel.injective (window_inj F inj) _) (next (.inl (.inl none)) 0)
    rw [show N.turn = _ from enlarged_turn F M distinct fresh bg] at other ⊢
    apply turn_marked F w (live true) hf (live false) _ ⟨q,g,c,hc,spec,alt⟩ other
    rintro h ⟨y,no⟩
    obtain ⟨u,hu⟩ := s.surjective (y+z)
    refine ⟨u,fun fixed => no (fun k => ?_)⟩
    have shift := fixed k
    change h (s (u-inc (k,k))-z) i = h (s u-z) i at shift
    rw [map_sub,turn,hu,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right] at shift
    exact shift
  obtain ⟨S',b',a',t',p',r',⟨h',yes',dep'⟩,planes'⟩ :=
    follow_read F M distinct fresh w prev ok T rule v target pos R inj rot cycle off bg loc
      (live false) next bars flag
  exact ⟨S',b',a',t',p',r',⟨h',yes',Or.inr dep'⟩,planes'⟩

end QuarterTurns.Copies
