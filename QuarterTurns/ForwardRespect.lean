import QuarterTurns.ForwardPlanes
import QuarterTurns.ForwardLocks

/-! Any background output observing only the local wire bits, the
coordinates and the visible position recipe admits a common bar
partition with all ordinary variables on every plane. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests Read
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

theorem permissions_eq {s : Bool} {v : Book.Vertex N l} {z t : XY N}
    (e : modeSame N l v z t s) :
    permitsAt N l s v z = permitsAt N l s v t := by
  unfold permitsAt planAt
  by_cases plain : chooseMode N l s v z = .plain
  · rw [← e.1,plain]
    funext j
    cases j <;> simp [available,recipe,PositionSeed.Recipe.plain,
      PositionSeed.Recipe.firstLive,PositionSeed.Recipe.secondLive,Seed.everywhere]
  · rw [e.1,e.2 plain]

theorem visible_eq {a : Addr N l} {z t : XY N} (h : SameAt N l (owner N l a) z t) :
    visibleAt N l a z = visibleAt N l a t := by
  funext j
  exact propext (and_congr_right (h.wires j))

theorem body_eq {a : Addr N l} {z t : XY N} (h : SameAt N l (owner N l a) z t) :
    body N l a z = body N l a t := by
  funext j
  rcases j with _|i
  · change packet N l a z = packet N l a t
    refine Prod.ext rfl (funext fun e => ?_)
    change decide (visibleAt N l a z e.1) = decide (visibleAt N l a t e.1)
    simp only [visible_eq N l h]
  · rcases i with j|(_|_)
    · exact congrFun h.coords j
    · exact permissions_eq N l h.first
    · exact permissions_eq N l h.second

def Local (f : Plan N l) := ∀ (u : Low N l) (d : D N l) (z t : XY N),
  SameAt N l (owner N l (addressOf N l (z,u,d))) z t → f (z,u,d) = f (t,u,d)

theorem supports [NeZero N] (f : Plan N l) (h : Local N l f) (a : A N l) :
    Mask.Supports (N,l) (fun z =>
      (f (fixedAt N l a z),card N l (body N l) (fixedAt N l a z))) := by
  let addr := addressOf N l (fixedAt N l a 0)
  obtain ⟨m,ok,eq⟩ := covered N l (owner N l addr)
  refine ⟨m,ok,?_⟩
  intro z t ht
  have he := eq z t ht
  refine Prod.ext (h _ _ _ _ he) ?_
  funext k
  rcases k with i|i|i|i
  · cases i <;> rfl
  · rfl
  · rfl
  · exact congrFun (body_eq N l (a := addr) he) i

theorem respects [NeZero N] (sol : Problem (N,l)) (f : Plan N l) (h : Local N l f) :
    Planes N l (body N l) f := fun a => (supports N l f h a).respects sol

theorem mask_entries [NeZero N] (f : Plan N l) (h : Local N l f) (a : A N l) :
    Mask.Supports (N,l) (fun z =>
      (Bundle.entry (basic N l f) (pos N l a z),
       label N l (body N l) (Bundle.origin (basic N l f) (pos N l a z)))) := by
  apply (supports N l f h a).factor
  intro z t e
  obtain ⟨p,q⟩ := Prod.mk.inj e
  simp only [entry,indexAt,label,origin,readAt,p,q]

end
end QuarterTurns.Circuit.Layout.Forward
