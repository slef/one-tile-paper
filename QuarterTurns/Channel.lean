import QuarterTurns.Frame
import QuarterTurns.Lift

/-! From the finite group equations to the two basic channel tests.
The remaining coordinates G may contain window digits with carries.
Only the monitored output P needs to be a direct factor. -/
namespace QuarterTurns.Channel
open Function Lift
variable {G P B : Type} [AddCommGroup G] [AddCommGroup P]

def offsets (w : B → G) (f : P → G) (t : B × P) : G × P :=
  (w t.1 + f t.2,t.2)

omit [AddCommGroup P] in
theorem injective {w : B → G} (hw : Injective w) (f : P → G) :
    Injective (offsets w f) := by
  rintro ⟨b,e⟩ ⟨b',e'⟩ h
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (hw (add_right_cancel h)) rfl

variable {S : Set (G × P)} {w : B → G} (h : Exact S (offsets w 0))

noncomputable def record (h : Exact S (offsets w 0)) (z : G) : B × P :=
  (h (z,0)).exists.choose

noncomputable def output (h : Exact S (offsets w 0)) (z : G) := -(record h z).2

theorem basic (h : Exact S (offsets w 0)) (z : G) (b : B) (p : P) :
    (z-w b,p) ∈ S ↔ b = (record h z).1 ∧ p = output h z := by
  have he : (z,0) - offsets w 0 (record h z) ∈ S := (h (z,0)).exists.choose_spec
  constructor
  · intro hm
    have e : (b,-p) = record h z :=
      (h (z,0)).unique (by simpa [offsets] using hm) he
    rw [output,← e]
    simp
  · rintro ⟨rfl,rfl⟩
    simpa [offsets,output] using he

/-- The output offsets of a clock test can repeat. The index of
the batch also records the input offset. -/
def batch {X : Type} (w : B → G) (f : X → G) (g : X → P) (t : B × X) : G × P :=
  (w t.1 + f t.2,g t.2)

theorem batch_member {X : Type} (h : Exact S (offsets w 0)) (f : X → G) (g : X → P) (z : G) (y : P) (b : B) (e : X) :
    (z,y) - batch w f g (b,e) ∈ S ↔
      b = (record h (z-f e)).1 ∧ g e + output h (z-f e) = y := by
  change (z-(w b+f e),y-g e) ∈ S ↔ _
  rw [add_comm (w b),← sub_sub,basic h]
  exact and_congr_right' (by rw [sub_eq_iff_eq_add',eq_comm])

theorem batch_equation {X : Type} (h : Exact S (offsets w 0)) (f : X → G) (g : X → P) :
    Exact S (batch w f g) ↔ ∀ z, Bijective (fun e => g e + output h (z-f e)) := by
  simp only [Exact,Prod.forall,bijective_iff_existsUnique]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro y
  constructor
  · rintro ⟨⟨b,e⟩,hp,hu⟩
    refine ⟨e,((batch_member h _ _ _ _ _ _).mp hp).2,fun e' he => ?_⟩
    exact (Prod.mk.inj (hu ((record h (z-f e')).1,e')
      ((batch_member h _ _ _ _ _ _).mpr ⟨rfl,he⟩))).2
  · rintro ⟨e,he,hu⟩
    refine ⟨((record h (z-f e)).1,e),(batch_member h _ _ _ _ _ _).mpr ⟨rfl,he⟩,?_⟩
    rintro ⟨b,u⟩ hp
    obtain ⟨hb,he'⟩ := (batch_member h _ _ _ _ _ _).mp hp
    obtain rfl := hu u he'
    rw [hb]

theorem member (h : Exact S (offsets w 0)) (f : P → G) (z : G) (y : P) (b : B) (e : P) :
    (z,y) - offsets w f (b,e) ∈ S ↔
      b = (record h (z-f e)).1 ∧ e + output h (z-f e) = y :=
  batch_member h f id z y b e

theorem equation (h : Exact S (offsets w 0)) (f : P → G) :
    Exact S (offsets w f) ↔ ∀ z, Bijective (fun e => e + output h (z-f e)) :=
  batch_equation h f id

open scoped Classical in
noncomputable def shift (g : G) (e : P) := if e = 0 then g else 0

/-- Move just the zero-output slice of T₀. -/
theorem invariance (h : Exact S (offsets w 0)) (g : G) :
    Exact S (offsets w (shift g)) ↔ ∀ z, output h (z-g) = output h z := by
  classical
  rw [equation h]
  apply forall_congr'
  intro z
  constructor
  · intro pass
    by_contra hn
    have diff : output h (z-g) - output h z ≠ 0 := sub_ne_zero.mpr hn
    apply diff
    apply pass.1
    simp [shift,diff]
  · intro eq
    have same : (fun e => e + output h (z-shift g e)) = (fun e : P => e + output h z) := by
      funext e
      by_cases he : e = 0 <;> simp [shift,he,eq]
    rw [same]
    exact (Equiv.addRight _).bijective

variable {ι : Type} {K Q : ι → Type} [∀ i, AddCommGroup (Q i)]
    [Fintype ι] [Nonempty ι] [∀ i, Fintype (Q i)]

/-- The factorization assumption says each output responds only to its
own designated input among the simultaneously varied directions. -/
theorem exclusion {E : Set (G × ((i : ι) → Q i))} (base : Exact E (offsets w 0))
    (prev : ι → ι) (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (move : ((i : ι) → K i) → G) (c : G → ∀ i, K i → Q i)
    (independent : ∀ z k i, output base (z - move k) i = c z i (k i)) :
    (∀ f : ∀ i, Q (prev i) → K i,
      Exact E (offsets w (fun e => move (fun i => f i (e (prev i)))))) ↔
      ∀ z, ¬∀ i, Frame.Active (c z i) := by
  simp_rw [equation base]
  rw [forall_comm]
  apply forall_congr'
  intro z
  rw [← Frame.exclusion prev cycle (c z)]
  apply forall_congr'
  intro f
  apply iff_of_eq
  congr 1
  funext e i
  exact congrArg (e i + ·) (independent z _ i)

end QuarterTurns.Channel
