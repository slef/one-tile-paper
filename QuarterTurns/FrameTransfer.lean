import QuarterTurns.VertexCompiler
import QuarterTurns.PositionPorts

/-! Move the active frame line to any chosen site, keeping both
the tag and the monitored background output unchanged. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Position Guard
attribute [local instance] Circuit.primeFact
variable (N : ℕ) (l : List Shape) [NeZero N]
variable {K Y Z H : Type}

theorem invariant {g : W N l → Y} (both : ∀ b w, Constant (primary N l) g b w)
    (w : W N l) (p : SquareAt N l (.inr none)) :
    g (w - inc N l none p) = g w := by
  obtain ⟨k,t,rfl⟩ := Guard.span (line N l none).raised p
  rw [map_add,← sub_sub]
  exact (both true (w - inc N l none (k,k)) t).trans (both false w k)

theorem enabled {f : W N l → Y} {a : W N l → Z} {data : W N l → H} {tag : Z}
    (u : Lines (spin N l) K)
    (dep : Factors (read N l none) f)
    (live : ∃ w, ¬ Constant (primary N l) f false w)
    (tests : policy (primary N l) u f a tag data) (z : W N l) (hit : a z = tag) :
    Constant u data false z := by
  obtain ⟨y,no⟩ := live
  let d := read N l none z - read N l none y
  let p := (lift d.1,lift d.2)
  let w := z - inc N l none p
  have eq : read N l none w = read N l none y := by
    unfold w
    rw [map_sub, Layout.same]
    simp [p,d,Prod.ext_iff]
  have sa := invariant N l (fun b x => (tests b x).2.1)
  have sd := invariant N l (fun b x => (tests b x).2.2.2.1)
  have e := (tests false w).2.2.2.2 (mt (dep.same (primary N l) eq false).mp no)
    ((sa z p).trans hit)
  intro k
  exact (sd (z-u.dir false k) p).symm.trans ((congrArg data (sub_right_comm z _ _)).trans
    ((e k).trans (sd z p)))

end QuarterTurns.Circuit.Layout.Book
