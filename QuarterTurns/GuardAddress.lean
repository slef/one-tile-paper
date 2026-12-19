import QuarterTurns.Control
import QuarterTurns.GuardedPhase

/-! Address coordinates from the guarded sum equation. The separate
coordinates can be read by unconditional kernel tests. Only invariance
of the sum in the anti-diagonal direction needs the frame. -/
namespace QuarterTurns.Guard
open Function Layers Position
variable {W X A K H D B : Type} [AddCommGroup W] [AddCommGroup X]
    {s : W ≃+ W} {p : ℕ} [Fact p.Prime]
    (x y : W →+ ZMod p) (r : Lines s K) (u : Lines s H)
    {left : W →+ X} {a : W → A} {T U S : W → ZMod p}

theorem address (split : Surjective (left.prod (x.prod y))) (ha : Factors left a)
    (live : ∃ w, ¬Constant r a false w)
    (dir : ∀ t, ∃ h, x (u.dir false h) = t ∧ y (u.dir false h) = -t)
    (ht : Factors x T) (hu : Factors y U) (sum : ∀ w, T w + U w = S w)
    (pair : Pair r u a S) (varies : Frame.Active U) :
    ∃ c t u : ZMod p, c ≠ 0 ∧ ∀ w, T w = c*x w + t ∧ U w = c*y w + u := by
  have hs : Factors (x.prod y) S := by
    intro w z e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rw [← sum,← sum,ht _ _ e₁,hu _ _ e₂]
  have fixed := Pair.forces r u pair live split ha hs
  have cover (i j : ZMod p) : ∃ w, x w = i ∧ y w = j := by
    obtain ⟨w,e⟩ := split (0,i,j)
    exact ⟨w,Prod.mk.inj (Prod.mk.inj e).2⟩
  choose z hz gz using cover
  let t (i) := T (z i 0)
  let v (i) := U (z 0 i)
  let m (i) := S (z 0 i)
  have et (w) : T w = t (x w) := ht _ _ (hz _ _).symm
  have ev (w) : U w = v (y w) := hu _ _ (gz _ _).symm
  have eq (i j) : t i + v j = m (i+j) := by
    obtain ⟨h,hx,hy⟩ := dir i
    have e := sum (z i j)
    rw [et,ev,hz,gz] at e
    rw [e,← fixed _ h]
    apply hs
    exact Prod.ext (by simp [map_sub,hx,hz]) (by simp [map_sub,hy,gz,add_comm])
  obtain ⟨w,b,ne⟩ := varies
  have active : Frame.Active v := ⟨y w,y b,by rwa [← ev,← ev]⟩
  obtain ⟨c,nz,_,_,e,f⟩ := Symbol.address t v m eq active
  exact ⟨c,t 0,v 0,nz,fun w => ⟨(et w).trans (e _),(ev w).trans (f _)⟩⟩

/-- In the canonical assignment, the sum is constant on the chosen
anti-diagonal. No invariance under the perpendicular shift is needed. -/
theorem address_forward (quiet : ∀ w, Constant r a true w)
    (guard : ∀ b w, Constant u a b w)
    (rest : ∀ b k, x (r.dir b k) = 0 ∧ y (r.dir b k) = 0)
    (dir : ∀ h, x (u.dir false h) + y (u.dir false h) = 0) :
    Pair r u a (fun w => x w + y w) := by
  apply Pair.realize r u quiet _ guard
  · intro b w k
    simp [map_sub,(rest b k).1,(rest b k).2]
  · intro w k
    simp only [map_sub]
    rw [sub_add_sub_comm,dir,sub_zero]

/-- Lift the anti-diagonal of an address square. -/
def anti (sq : ∀ z, s (s z) = -z) (inc : Sq (p*p) →+ W) : Lines s (Coord p) :=
  lines sq (fun k => inc (k,-k))
    (fun k => by rw [← map_neg]; rfl)
    (by rw [neg_zero,show ((0,0) : Sq (p*p)) = 0 from rfl,map_zero])

theorem anti_dirs (sq : ∀ z, s (s z) = -z) (inc : Sq (p*p) →+ W)
    (hx : ∀ z, x (inc z) = low p z.1) (hy : ∀ z, y (inc z) = low p z.2) :
    (∀ t, ∃ h, x ((anti sq inc).dir false h) = t ∧ y ((anti sq inc).dir false h) = -t) ∧
    ∀ h, x ((anti sq inc).dir false h) + y ((anti sq inc).dir false h) = 0 := by
  constructor
  · intro t
    exact ⟨lift t,by simp [anti,lines,hx,hy]⟩
  · intro h
    simp [anti,lines,hx,hy]

end QuarterTurns.Guard
