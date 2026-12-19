import QuarterTurns.ShiftFamily

/-! Rotated exclusion on the same ambient graph as the activity and
invariance tests. The outputs outside the selected cycle remain free. -/
namespace QuarterTurns.ShiftFamily
open Function Channel Lift
variable {G P W B ι : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup W]
    {w : B → G} {E : Set (G × P)} {σ : G ≃+ G} {τ : P ≃+ P}
    {J Q : ι → Type} [∀ i, DecidableEq (J i)] [∀ i, AddCommGroup (Q i)]
    {K : ∀ i, J i → Type} [∀ i j, AddCommGroup (K i j)]
    (π : P →+ ∀ i, Q i) (prev : ι → ι)
    (pick : W × (∀ i j, K i j) → G) (tag : ∀ i, J i)

def exclude (f : ∀ i, Q (prev i) → K i (tag i)) (p : P) :=
  digitMove pick tag (fun i => f i (π p (prev i)))

variable (u : ∀ i, Q i ≃+ Q i) (v : ∀ i j, K i j ≃+ K i j)
    (out : ∀ p i, π (τ p) i = u i (π p i))
    (inp : ∀ k, σ (pick (0,k)) = pick (0,fun i j => v i j (k i j)))

include out inp in
theorem exclude_closed : Closed σ τ (exclude π prev pick tag) := by
  intro f
  refine ⟨fun i q => v i (tag i) (f i ((u (prev i)).symm q)),fun p => ?_⟩
  simp only [exclude,digitMove,inp,out,AddEquiv.symm_apply_apply]
  congr 2
  funext i j
  by_cases hj : j = tag i
  · subst j; simp
  · simp [hj]

variable [Fintype B] [Fintype P] [Fintype ι] [Nonempty ι] [∀ i, Fintype (Q i)]
    (base : Exact E (offsets w 0)) (inj : Injective w) (stable : Stable w σ)
    (onto : Surjective π) (cycle : ∀ i j, ∃ n : ℕ, prev^[n] i = j)
    (context : G →+ W × (∀ i j, K i j)) (right : RightInverse pick context)
    (c : W → ∀ i, ((j : J i) → K i j) → Q i)
    (read : ∀ z i, π (output base z) i = c (context z).1 i ((context z).2 i))

include out inp inj stable onto cycle right read

theorem excluded :
    Pass w σ τ (exclude π prev pick tag) E ↔
      ∀ a, ¬∀ i, Symbol.Uses (c a i) (tag i) := by
  rw [iff_plain _ _ _ _ inj stable (exclude_closed π prev pick tag u v out inp)]
  let d := direct_exact (π ∘ output base)
  have he (z i) : output d z i = c (context z).1 i ((context z).2 i) := by
    rw [direct_read]; exact read z i
  rw [← projected_forbid d prev cycle c context pick right he tag]
  apply forall_congr'
  intro f
  exact project base π onto (fun e => digitMove pick tag (fun i => f i (e (prev i))))

theorem allowed (ok : (∀ i, J i) → Prop) :
    (∀ t, ¬ok t → Pass w σ τ (exclude π prev pick t) E) ↔
      ∀ a t, (∀ i, Symbol.Uses (c a i) (t i)) → ok t := by
  classical
  have eq (t) := excluded π prev pick t u v out inp base inj stable onto cycle context right c read
  constructor
  · exact fun h a t all => by_contra (fun bad => (eq t).mp (h t bad) a all)
  · exact fun h t bad => (eq t).mpr (fun a all => bad (h a t all))

end QuarterTurns.ShiftFamily
