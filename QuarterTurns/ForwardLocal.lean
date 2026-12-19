import QuarterTurns.ForwardPorts

/-! The canonical background table respects the same bar partition
as the ordinary records. In a plain position recipe the displacement
is zero and both private outputs are independent of the position. -/
namespace QuarterTurns.Circuit.Layout.Forward
open Function Parameters Layers Position Book VertexTests
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)
    {z t : XY N} {u : Low N l} {d : D N l}
    (h : SameAt N l (owner N l (addressOf N l (z,u,d))) z t)

include h
theorem position_same (s j : Bool) :
    observed N l s j (z,u,d) = observed N l s j (t,u,d) ∧
    privateOut N l s j (z,u,d) = privateOut N l s j (t,u,d) ∧
    delta N l s (z,u,d) = delta N l s (t,u,d) := by
  let v := owner N l (addressOf N l (z,u,d))
  have e : modeSame N l v z t s := by cases s; exact h.first; exact h.second
  have ec : chosen N l s (z,u,d) = chosen N l s (t,u,d) := congrArg (recipe N l s) e.1
  unfold observed privateOut delta
  rw [← ec]
  by_cases a : chooseMode N l s v z = .plain
  · have eq : chosen N l s (z,u,d) = recipe N l s .plain := congrArg (recipe N l s) a
    rw [eq]
    exact plain N l s j _ _ _ _ _ _
  · have eq : indexAtSide N l s (z,u,d) = indexAtSide N l s (t,u,d) := e.2 a
    rw [eq]
    exact ⟨rfl,rfl,rfl⟩

theorem emit_same : emit N l (z,u,d) = emit N l (t,u,d) := by
  funext k
  rcases k with ⟨s,j,_|_⟩|⟨i,j,k⟩|⟨i,k⟩
  · exact congrArg Prod.fst (position_same N l h s j).1
  · exact congrArg Prod.snd (position_same N l h s j).1
  · fin_cases k <;> rfl
  · have e := compare_same N l i h
    fin_cases k
    · exact congrArg (fun x => x.2.1.1) e
    · exact congrArg (fun x => x.2.1.2) e
    · exact congrArg (fun x => x.2.2) e

theorem highs_same : highs N l (z,u,d) = highs N l (t,u,d) := by
  funext k
  rcases k with i|(_|i)
  · have e : (fun a : Bool × Bool => privateOut N l a.1 a.2 (z,u,d)) =
        (fun a : Bool × Bool => privateOut N l a.1 a.2 (t,u,d)) :=
      funext fun a => (position_same N l h a.1 a.2).2.1
    rw [highs,highs,e]
  · rfl
  · have eq := congrArg Prod.fst (compare_same N l i h)
    exact Prod.ext eq rfl

omit h in
theorem local_outputs : Local N l (assemble N l) := by
  intro u d z t same
  have eq (s : Bool) := (position_same N l same s false).2.2
  unfold assemble outputAt
  rw [emit_same N l same,highs_same N l same,eq,eq]

omit h in
theorem plane_records [NeZero N] (sol : Problem (N,l)) :
    Planes N l (body N l) (assemble N l) :=
  respects N l sol _ (local_outputs N l)

end
end QuarterTurns.Circuit.Layout.Forward
