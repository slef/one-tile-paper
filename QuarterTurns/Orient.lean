import QuarterTurns.Guard
import QuarterTurns.CompiledTile

/-! Choosing one common orientation for all directional constraints.
The rotation of a sliding window can include a common translation. -/
namespace QuarterTurns.Guard
open Function Channel Lift Layers
variable {G P B A K : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup A]
    {w : B → G} {σ : G ≃+ G} {τ : P ≃+ P} {E : Set (G × P)}

theorem rotated_output (base : Exact E (offsets w 0))
    (other : Exact (Prod.map σ τ ⁻¹' E) (offsets w 0))
    {v : G} {e : Equiv.Perm B} (he : ∀ b, σ (w b) = w (e b) + v) (x : G) :
    τ (output other x) = output base (σ x - v) := by
  let b := (record other x).1
  have hm := (basic other x b _).mpr ⟨rfl,rfl⟩
  change (σ (x - w b), τ (output other x)) ∈ E at hm
  rw [map_sub,he,add_comm,← sub_sub] at hm
  exact ((basic base _ _ _).mp hm).2

variable (a : View τ A) (r : Lines σ K)

theorem rotated_lit (stable : ShiftFamily.Stable w σ)
    (base : Exact E (offsets w 0)) (other : Exact (Prod.map σ τ ⁻¹' E) (offsets w 0))
    (surj : Surjective (r.next false)) (h : Lit a r base true) : Lit a r other false := by
  obtain ⟨v,e,he⟩ := stable
  obtain ⟨z,k,l,ne⟩ := h
  obtain ⟨x,hx⟩ := σ.surjective (z+v)
  obtain ⟨k,rfl⟩ := surj k
  obtain ⟨l,rfl⟩ := surj l
  have eq (m : K) : a.turn (signal a r other false x m) =
      signal a r base true z (r.next false m) := by
    rw [signal,← a.commute,rotated_output base other he,map_sub,hx,r.turn]
    rw [add_sub_right_comm,add_sub_cancel_right]
    rfl
  exact ⟨x,k,l,fun h => ne (by rw [← eq,← eq,h])⟩

variable {U H I : Type} {M : Layer (G × P) U (B × P) H}
    {T : I → Finset (G × P)} (off : M.offset = offsets w 0)
    (bg : M.turn = Prod.map σ τ)

theorem base_of_tests (off : M.offset = offsets w 0) (h : M.Tests T E) :
    Exact E (offsets w 0) := off ▸ M.basic_exact T h

include off bg in
theorem orient [Nonempty U] [Fintype B] (stable : M.Stable)
    (surj : Surjective (r.next false)) (h : M.Tests T E)
    (bars : Partition M.d (M.π ⁻¹' E))
    (live : ∃ b, Lit a r (base_of_tests off h) b) :
    ∃ (S : Set (G × P)) (pass : M.Tests T S), Partition M.d (M.π ⁻¹' S) ∧
      Lit a r (base_of_tests off pass) false := by
  obtain ⟨_|_,h'⟩ := live
  · exact ⟨E,h,bars,h'⟩
  obtain ⟨pass,part⟩ := Rotation.reorient M h bars
  rw [bg] at pass part
  exact ⟨_,pass,part,rotated_lit a r (M.input_stable off bg stable).2
    (base_of_tests off h) (base_of_tests off pass) surj h'⟩

end QuarterTurns.Guard
