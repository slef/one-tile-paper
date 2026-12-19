import QuarterTurns.OrdinaryTests

/-! Lift a test of selected coordinates into a shared exact cover.
The other outputs are free, including outputs that depend on the
selected inputs. The window offsets need not form a subgroup. -/
namespace QuarterTurns.Monitor
open Function Channel Lift
variable {G P X Q B T : Type}
    [AddCommGroup G] [AddCommGroup P] [AddCommGroup X] [AddCommGroup Q]
    (w : B → G) (inc : X →+ G) (π : P →+ Q) (r : T → X × Q)

abbrev Fiber := {u : T × P // π u.2 = (r u.1).2}

def spread (u : B × Fiber π r) : G × P :=
  (w u.1 + inc (r u.2.val.1).1,u.2.val.2)

omit [AddCommGroup X] in
/-- The free offsets compensate for all unobserved components of h. -/
theorem cancel (onto : Surjective π) (h : T → P) :
    Bijective (fun u : Fiber π r => u.val.2 + h u.val.1) ↔
      Bijective (fun t => (r t).2 + π (h t)) := by
  constructor
  · intro pass
    constructor
    · intro a b eq
      obtain ⟨p,hp⟩ := onto ((r a).2 + π (h a))
      have build (t) (e : π p = (r t).2 + π (h t)) : π (p - h t) = (r t).2 := by
        rw [map_sub,e,add_sub_cancel_right]
      have he := pass.1 (a₁ := ⟨(a,p-h a),build a hp⟩)
        (a₂ := ⟨(b,p-h b),build b (hp.trans eq)⟩) (by simp)
      exact congrArg (fun u => u.val.1) he
    · intro y
      obtain ⟨p,rfl⟩ := onto y
      obtain ⟨⟨⟨t,b⟩,hb⟩,rfl⟩ := pass.2 p
      exact ⟨t,by simpa only [map_add] using congrArg (· + π (h t)) hb.symm⟩
  · intro pass
    have read (u : Fiber π r) : π (u.val.2 + h u.val.1) =
        (r u.val.1).2 + π (h u.val.1) := by rw [map_add,u.property]
    constructor
    · intro u v e
      have et := pass.1 (a₁ := u.val.1) (a₂ := v.val.1)
        ((read u).symm.trans ((congrArg π e).trans (read v)))
      exact Subtype.ext (Prod.ext et (add_right_cancel (by dsimp only at e; rw [et] at e; exact e)))
    · intro p
      obtain ⟨t,ht⟩ := pass.2 (π p)
      refine ⟨⟨(t,p-h t),?_⟩,sub_add_cancel _ _⟩
      change π (p - h t) = (r t).2
      rw [map_sub,← ht,add_sub_cancel_right]

variable {w} {E : Set (G × P)} (base : Exact E (offsets w 0))

def localView (f : G → P) (z : G) (x : X) := π (f (z + inc x))

theorem equation (base : Exact E (offsets w 0)) (onto : Surjective π) :
    Exact E (spread w inc π r) ↔
      ∀ z, Bijective (fun t => (r t).2 + π (output base (z - inc (r t).1))) := by
  rw [show spread w inc π r = batch w (fun u : Fiber π r => inc (r u.val.1).1)
    (fun u => u.val.2) from rfl, batch_equation base]
  exact forall_congr' (fun z => cancel π r onto (fun t => output base (z - inc (r t).1)))

theorem direct_iff (f : X → Q) :
    Exact (direct f) r ↔ ∀ x, Bijective (fun t => (r t).2 + f (x - (r t).1)) := by
  simp only [Lift.Exact,Prod.forall,bijective_iff_existsUnique]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply existsUnique_congr
  intro t
  change y - (r t).2 = f (x - (r t).1) ↔ _
  rw [sub_eq_iff_eq_add',eq_comm]

theorem slices (base : Exact E (offsets w 0)) (onto : Surjective π) :
    Exact E (spread w inc π r) ↔
      ∀ z, Exact (direct (localView inc π (output base) z)) r := by
  rw [equation inc π r base onto]
  simp_rw [direct_iff,localView,map_sub,← add_sub_assoc]
  constructor
  · exact fun h z x => h (z + inc x)
  · intro h z
    simpa using h z 0

end QuarterTurns.Monitor
