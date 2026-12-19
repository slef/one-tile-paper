import QuarterTurns.WireBits

/-! Guard every shift of the core that preserves one selected
coordinate. This gives a one-variable function on each bar plane. -/
namespace QuarterTurns.Circuit.Layout.Book
open Function Parameters Layers Position Guard
attribute [local instance] Circuit.primeFact Layout.lowFinite Layout.wideFinite
noncomputable section
open scoped Classical
variable (N : ℕ) (l : List Shape)

theorem frame_split : Surjective ((read N l none).prod (keep N l)) := by
  rintro ⟨⟨a,b⟩,w,d⟩
  let z : W N l := ((w,fun j => Prod.map lift lift (positions N l d j)),0)
  refine ⟨inc N l none (lift a,lift b) + z,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change read N l none (_ + z) = _
    rw [map_add,Layout.same]
    simp [read,z,positions]
  · exact zero_add _
  · funext i
    change x N l (some i) (_ + z) = d i
    rw [map_add]
    simp only [x,AddMonoidHom.comp_apply,Layout.apart N l (some i) none (by simp),map_zero,zero_add]
    simp [read,z,positions]

variable [NeZero N] {J : Type} [AddCommGroup J] (f : Base N →+ J)

def preserve := lines (twice N l) (fun u : ↥f.ker => expand N l u.val)
  (fun u => map_neg _ u.val) (map_zero _)

def Locked {Y K : Type} (frame : W N l → Y) (a : W N l → K) :=
  Factors (keep N l) a ∧ Guard.Pair (primary N l) (preserve N l f) frame a

theorem on_plane {Y K : Type} {frame : W N l → Y} {a : W N l → K}
    (dep : Factors (read N l none) frame)
    (live : ∃ w, ¬ Constant (primary N l) frame false w)
    (lock : Locked N l f frame a) (r : A N l) {z z' : Cell}
    (same : f (Core.plane N (P N) (Q N) z) = f (Core.plane N (P N) (Q N) z')) :
    a (pos N l r z) = a (pos N l r z') := by
  have fixed := Guard.Pair.forces _ _ lock.2 live (frame_split N l) dep lock.1
  let u : ↥f.ker := ⟨Core.plane N (P N) (Q N) z' - Core.plane N (P N) (Q N) z,
    by rw [AddMonoidHom.mem_ker,map_sub,same,sub_self]⟩
  have eq := fixed (pos N l r z') u
  change a (pos N l r z' - expand N l u.val) = _ at eq
  rwa [show pos N l r z' - expand N l u.val = pos N l r z by simp [pos,expand,u]] at eq

theorem function_of {Y K : Type} [Nonempty K] {frame : W N l → Y} {a : W N l → K}
    (dep : Factors (read N l none) frame)
    (live : ∃ w, ¬ Constant (primary N l) frame false w)
    (lock : Locked N l f frame a) (r : A N l) {Z : Type} (g : Cell → Z)
    (h : ∀ z z', g z = g z' → f (Core.plane N (P N) (Q N) z) =
      f (Core.plane N (P N) (Q N) z')) :
    ∃ b : Z → K, ∀ z, a (pos N l r z) = b (g z) := by
  refine ⟨Function.extend g (fun z => a (pos N l r z)) (fun _ => Classical.arbitrary _),?_⟩
  intro z
  have hz : ∃ t, g t = g z := ⟨z,rfl⟩
  rw [Function.extend_def,dite_eq_left hz]
  exact on_plane N l f dep live lock r (h z _ hz.choose_spec.symm)

end
end QuarterTurns.Circuit.Layout.Book
