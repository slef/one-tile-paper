import QuarterTurns.ReductionMap

/-! The numerical compiler preserves full periodicity on decoding.
This concerns the actual output of the search, with arbitrary repeated
representatives and label order. -/
namespace QuarterTurns.Numerical
open Certificate Function Orbit Square Lift Layers Reduction Periodic

variable {G A B H I : Type} [AddCommGroup G]
    {F : Layer G A B H} {L : Deck} {T : I → Finset G} {n : ℤ}

theorem Lists.periodic (ls : Lists F L T) (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty)
    (hn : 0 < n) (h : Tiling n (output (F.m,F.d,L))) :
    ∃ S : Set G, (∀ i k, Exact S (fun t : ↥(T i) => spin F.turn k t.val)) ∧
      Bars n F.d (F.π ⁻¹' S) := by
  have nv := ls.nonempty valid
  let u := raw (F.m,F.d,L)
  have hc := code_good u
  have hv : Nonvoid (prepare u) := Numerical.valid nv
  rw [output,sanitize,ite_eq_left (ls.legal hm valid)] at h
  obtain ⟨X,hX,per⟩ := Periodic.packed (hc.assembled hv F.d)
    (fun a => tab_bars _ a.val.2) (hc.symmetry hv) hn h
  have all := (hc.common hv F.d X).mp hX
  have eqs (l : Shape) (hl : l ∈ bases (clean F.m L)) (b : Cell) (hb : b ∈ shifts F.m)
      (k : Fin 4) : Equation F.d (Occupied X) (lifted F.m F.d l b k) := by
    obtain ⟨D⟩ := separated (by exact_mod_cast hm) (by exact_mod_cast F.pos : (0 : ℤ) < F.d) l hb k
    exact (table_iff D X).mp (all _ ((mem_rotated _).mpr ⟨l,hl,b,hb,k,rfl⟩))
  obtain ⟨S,hS,inj,eq⟩ := extract F nv _ eqs
  refine ⟨S,fun i k => ?_,Occupied X,fun a x v => by simp only [Occupied,Set.mem_ofPred_eq,per a x v],inj,eq⟩
  obtain ⟨l,hl,hi⟩ := ls.full i
  exact (exact_row F hm hi S k).mp (hS _ ((mem_clean _ _ _).mpr ⟨l,hl,rfl⟩) k)

variable [Fintype G] [Nonempty A] [Fintype B] [Nonempty B] [Fintype I]

theorem periodic_windows (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty)
    (ls : Lists F L (F.batch T valid).test)
    (hn : 0 < n) (h : Tiling n (output (F.m,F.d,L))) :
    ∃ (S : Set G) (h : F.Tests T S), ∀ a, ∃ P,
      Repeats n P ∧ Read.Respects (F.record (F.basic_exact T h) a) P := by
  obtain ⟨S,hS,bars⟩ := ls.periodic hm (F.batch T valid).nonempty hn h
  have tests := (F.tests_iff T valid S).mp hS
  exact ⟨S,tests,F.periodic_read (F.basic_exact T tests) bars⟩

end QuarterTurns.Numerical
