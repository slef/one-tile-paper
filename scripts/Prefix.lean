import LeanTrominoes.Tiling.Tromino.TrominoFiniteListExclusionChunks

/-! Check long exclusion certificates in small groups. Each node is
checked against the entire remaining list, preserving child indices. -/
namespace LeanTrominoes.TrominoFiniteListExclusion

theorem prefix_pair {t : Tromino} (n m : Nat) {cs : List Node}
    (first : checkPrefix t n cs = true)
    (rest : checkPrefix t m (cs.drop n) = true) :
    checkPrefix t (n + m) cs = true := by
  induction n generalizing cs with
  | zero => simpa using rest
  | succ n ih =>
    rw [Nat.succ_add]
    cases cs with
    | nil => simp [checkPrefix]
    | cons x xs =>
      simp only [checkPrefix, Bool.and_eq_true] at first ⊢
      exact ⟨first.1, ih first.2 rest⟩

end LeanTrominoes.TrominoFiniteListExclusion
