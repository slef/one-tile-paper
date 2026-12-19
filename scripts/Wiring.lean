import LeanTrominoes.Tiling.Completion.CompletionCircuitCertificates

/-! Split the universal checks in Circuit.Checked into contiguous
pieces. Every check still uses the full circuit to read neighbors. -/
namespace LeanTrominoes.CompletionPattern.LBricks.Circuit

theorem check_parts {α : Type} {P : α → Prop} {xs : List α} (n : Nat)
    (first : ∀ x ∈ xs.take n, P x) (rest : ∀ x ∈ xs.drop n, P x) :
    ∀ x ∈ xs, P x := by
  intro x hx
  have mem : x ∈ xs.take n ++ xs.drop n := by simpa using hx
  exact (List.mem_append.mp mem).elim (first x) (rest x)

theorem check_indices {c : Circuit}
    (h : ∀ i ∈ List.range c.nodes.length, ∀ node ∈ c.nodes[i]?, c.NodeCheck i node) :
    ∀ i : Fin c.nodes.length, c.NodeCheck i.val c.nodes[i.val] := by
  intro i
  exact h i.val (List.mem_range.mpr i.isLt) _ (by simp)

end LeanTrominoes.CompletionPattern.LBricks.Circuit
