import QuarterTurns.Forbidden
import QuarterTurns.Seed

/-! Ordinary variables. Only the chosen digit is advanced by the clock.
All other private outputs retain their inputs. -/
namespace QuarterTurns.Ordinary
open Function Blocks Lift Channel

variable {J A B : Type} [DecidableEq J] {I H K : J → Type}
    [AddCommGroup A] [AddCommGroup B]
    (P : ∀ j, K j ≃ Slot (I j) (H j) A B) (j : J)

def colour (k : ∀ i, K i) := label (P j (k j))

def view (s : A × B) (k : ∀ i, K i) :=
  (colour P j k, update k j ((P j).symm (advance s (P j (k j)))))

theorem uses [Nontrivial A] [Nontrivial B] [∀ i, Nonempty (K i)] (i : J) :
    Symbol.Uses (colour P j) i ↔ i = j := by
  constructor
  · rintro ⟨x,y,h,ne⟩
    exact by_contra fun neq => ne (by rw [colour,colour,h _ (Ne.symm neq)])
  · rintro rfl
    have act := ((Seed.everywhere Unit A).active (P i) ()).mpr rfl
    obtain ⟨x,y,ne⟩ := act
    apply (Symbol.uses_iff _ _).mpr
    exact ⟨fun _ => Classical.arbitrary _,x,y,by simpa [colour,Seed.everywhere,Seed.Layout.colour] using ne⟩

theorem invert [∀ i, AddCommGroup (K i)] [Fintype A] [Fintype B] [Finite (∀ i, K i)]
    (C : Blocks.Clock A B) (s : A × B) :
    Bijective (fun p : (A × B) × (∀ i, K i) =>
      (C.e p.1,0) + view P j (s-C.ρ p.1) p.2) := by
  apply Injective.bijective_of_finite
  rintro ⟨d,k⟩ ⟨e,l⟩ eq
  simp only [view,Prod.mk_add_mk,zero_add,Prod.mk.injEq] at eq
  have he := congrFun eq.2 j
  simp only [update_self] at he
  have same : (d,k j) = (e,l j) :=
    run_injective C s (P j) (P j) (Prod.ext eq.1 he)
  refine Prod.ext (Prod.mk.inj same).1 (funext fun i => ?_)
  by_cases hi : i = j
  · subst i; exact (Prod.mk.inj same).2
  · simpa only [update_of_ne hi] using congrFun eq.2 i

variable {G T : Type} [AddCommGroup G] {w : T → G}
    [∀ i, AddCommGroup (K i)]
    {E : Set (G × (A × B) × (∀ i, K i))}
    (base : Exact E (offsets w 0))

def test {D : Type} [AddCommGroup D] (w : T → G) (C : Blocks.Clock A B)
    (move : (A × B) → D → G) :=
  batch w (fun p : (A × B) × D => move p.1 p.2)
    (fun p => (C.e p.1,(0 : D)))

theorem exact [Fintype A] [Fintype B] [Finite (∀ i, K i)]
    (C : Blocks.Clock A B) (move : (A × B) → (∀ i, K i) → G)
    (symbol : G → J) (s : G → A × B) (perm : G → Equiv.Perm (∀ i, K i))
    (read : ∀ z d k, output base (z - move d k) =
      view P (symbol z) (s z - C.ρ d) (perm z k)) :
    Exact E (test w C move) := by
  rw [test,batch_equation base]
  intro z
  simp_rw [read]
  exact (invert P (symbol z) C (s z)).comp
    ((Equiv.refl (A × B)).prodCongr (perm z)).bijective

end QuarterTurns.Ordinary

namespace QuarterTurns.Channel
open Function Lift
variable {A B G T : Type} [Field A] [Fintype A] [DecidableEq A]
    [Field B] [Fintype B] [DecidableEq B] [AddCommGroup G]
    {w : T → G} (a : Clock.Multiplier A)
    {V K : Type} [Fintype V] [Fintype K] [Nonempty K] [AddCommGroup V] [AddCommGroup K]

/-- Force activity on an auxiliary line. The proof leaves the two
hidden output coordinates completely unrestricted. -/
theorem line_active {E : Set (G × (A × B) × V × K)} (base : Exact E (offsets w 0))
    (small : Fintype.card V < Fintype.card B)
    (nd : ¬ Fintype.card A ∣ Fintype.card V)
    (move : (A × B) × V × K → G)
    (pass : Exact E (batch w move (fun p => (Clock.e a p.1,0))))
    (z : G) (c : V → K → A × B)
    (read : ∀ d v k, (output base (z-move (d,v,k))).1 = c v k) :
    ∃ v, Frame.Active (c v) := by
  apply Clock.activity_of_bijective a c small nd
    (fun d v k => (output base (z-move (d,v,k))).2)
  have he := (batch_equation base _ _).mp pass z
  have eq (p : (A × B) × V × K) :
      (Clock.e a p.1,(0 : V × K)) + output base (z-move p) =
      (c p.2.1 p.2.2 + Clock.e a p.1,(output base (z-move p)).2) := by
    exact Prod.ext ((congrArg (_ + ·) (read p.1 p.2.1 p.2.2)).trans (add_comm _ _))
      (zero_add _)
  simp_rw [eq] at he
  exact he

end QuarterTurns.Channel

namespace QuarterTurns.Ordinary
open Function Lift Channel
variable {A B G T J : Type} [Field A] [Fintype A] [DecidableEq A]
    [Field B] [Fintype B] [DecidableEq B] [AddCommGroup G]
    {w : T → G} (a : Clock.Multiplier A) (b : Clock.Multiplier B)
    [Fintype J] {K : J → Type} [∀ j, AddCommGroup (K j)] [Fintype (∀ j, K j)]

theorem live {E : Set (G × (A × B) × (∀ i, K i))} (base : Exact E (offsets w 0))
    (move : (A × B) → (∀ i, K i) → G)
    (pass : Exact E (test w (Clock.offsets a b false) move))
    (z : G) (c : ((i : J) → K i) → A × B) (vary : ((i : J) → K i) → ∀ i, K i)
    (read : ∀ d k, (output base (z-move d k)).1 = c (vary k)) :
    ∃ j, Symbol.Uses c j := by
  apply Symbol.active
  have act : ∃ _ : Unit, ∃ k l, c (vary k) ≠ c (vary l) := by
    refine Clock.activity a (fun _ : Unit => c ∘ vary)
      (by simpa using Fintype.one_lt_card (α := B))
      (by simpa using (Fintype.one_lt_card (α := A)).ne') ?_
    intro t
    have inv := (batch_equation base _ _).mp pass z
    have he := (Equiv.ofBijective _ inv).sum_comp
      (fun p => if p.1 = t then (1:ℤ) else 0)
    rw [Fintype.sum_prod_type] at he
    conv_rhs at he => rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Equiv.ofBijective_apply,Prod.fst_add,Clock.offsets,read] at he
    simpa [add_comm] using he
  obtain ⟨_,x,y,h⟩ := act
  exact ⟨_,_,h⟩

end QuarterTurns.Ordinary
