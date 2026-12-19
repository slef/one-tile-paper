import QuarterTurns.Normalize

/-! A total many-one reduction, with a nonempty centrally symmetric
output even on malformed inputs. The intermediate problem is expressed
on the standard square quotient, without a choice of CRT decomposition. -/
namespace QuarterTurns.Numerical
open Certificate Function Orbit Square Lift Layers
noncomputable section
open scoped Classical

def Legal (p : Data) :=
  0 < p.1 ∧ 0 < p.2.1 ∧ NonemptyRows p.2.2

def Problem (p : Data) :=
  Legal p ∧ Feasible (ordinary (0 : Sq p.1)) (clean p.1 p.2.2) p.2.1

theorem legal_pr : PrimrecPred Legal := by
  have ls : Primrec (fun p : Data => bases p.2.2) :=
    Primrec.list_cons.comp (PR.fst (PR.snd Primrec.snd)) (PR.snd (PR.snd Primrec.snd))
  unfold Legal NonemptyRows
  refine (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
    ((Primrec.nat_lt.comp (Primrec.const 0) (PR.fst Primrec.snd)).and ?_)
  apply PR.all ls
  exact (Primrec.eq.comp Primrec.fst (Primrec.const [])).not.of_eq
    (fun p => by cases p.1 <;> simp)

theorem clean_nonempty {m : ℕ} {L : Deck} (h : NonemptyRows L) :
    NonemptyRows (clean m L) := by
  intro s hs
  obtain ⟨l,hl,rfl⟩ := (mem_clean _ _ _).mp hs
  obtain ⟨x,hx⟩ := h l hl
  exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem legal_iff (p : Data) (h : Legal p) : Tiles (tile p) ↔ Problem p := by
  rw [Problem,and_iff_right h]
  exact correct (ordinary (0 : Sq p.1)) h.1 (by exact_mod_cast h.2.1) (clean_nonempty h.2.2)

/-- A singleton test forces the full quotient. A two-point test then
gives two representations for every target. -/
def impossible : Data := (2,1,[0],[[0,(1,0)]])

theorem legal_impossible : Legal impossible := by
  refine ⟨by decide,by decide,?_⟩
  intro l hl
  simp [impossible,bases] at hl
  rcases hl with rfl|rfl <;> exact ⟨0,by simp⟩

theorem unsat : ¬ Problem impossible := by
  rintro ⟨_,S,tests,_⟩
  have t₁ : [0] ∈ bases (clean impossible.1 impossible.2.2) := by
    simp [bases,clean,impossible,canon,show ((0,0) : Cell) = 0 by rfl]
  have t₂ : [0,(1,0)] ∈ bases (clean impossible.1 impossible.2.2) := by
    simp [bases,clean,impossible,canon,show ((0,0) : Cell) = 0 by rfl]
  have full : ∀ z, z ∈ S := by
    intro z
    obtain ⟨x,hx,_⟩ := tests _ t₁ 0 z
    have e : x.val = 0 := by simpa using List.mem_toFinset.mp x.property
    change z - (ordinary (0 : Sq impossible.1)).π x.val ∈ S at hx
    simpa [e] using hx
  let a : Members [0,(1,0)] := ⟨0,by simp⟩
  let b : Members [0,(1,0)] := ⟨(1,0),by simp⟩
  have eq := (tests _ t₂ 0 0).unique (y₁ := a) (y₂ := b) (full _) (full _)
  have := congrArg (fun x => x.val.1) eq
  exact (by decide : (0 : ℤ) ≠ 1) this

def sanitize (p : Data) := if Legal p then p else impossible

theorem sanitized (p : Data) : Legal (sanitize p) := by
  unfold sanitize
  split
  · assumption
  · exact legal_impossible

def output (p : Data) := tile (sanitize p)

theorem output_comp : Computable output :=
  tile_comp.comp (Primrec.ite legal_pr Primrec.id (Primrec.const impossible)).to_comp

theorem output_correct (p : Data) : Tiles (output p) ↔ Problem p := by
  rw [output,legal_iff _ (sanitized p)]
  unfold sanitize
  split
  · rfl
  · rename_i h
    exact iff_of_false unsat (fun h' => h h'.1)

theorem output_shape (p : Data) :
    output p ≠ [] ∧ ∀ x : Cell, (1-x.1,1-x.2) ∈ output p ↔ x ∈ output p := by
  have nv := clean_nonempty (m := (sanitize p).1) (sanitized p).2.2
  exact ⟨nonempty nv,symmetric nv⟩

theorem reduction : Problem ≤₀ Tiles :=
  ⟨output,output_comp,fun p => (output_correct p).symm⟩

theorem coRE : LeanWang.CoREPred Problem :=
  (LeanWang.REPred.comp tiles_coRE output_comp).of_eq (fun p => not_congr (output_correct p))

variable {G A B H I : Type} [AddCommGroup G]
    {F : Layer G A B H} {L : Deck} {T : I → Finset G}

theorem Lists.legal (ls : Lists F L T) (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty) :
    Legal (F.m,F.d,L) := by
  refine ⟨hm,F.pos,fun l hl => ?_⟩
  obtain ⟨i,hi⟩ := ls.sound _ hl
  obtain ⟨g,hg⟩ := valid i
  obtain ⟨x,hx,_⟩ := (hi _).mp hg
  exact ⟨x,hx⟩

variable [Fintype G] [Nonempty A] [Fintype B] [Nonempty B] [Fintype I]

theorem problem_iff_windows (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty)
    (ls : Lists F L (F.batch T valid).test) :
    Problem (F.m,F.d,L) ↔ ∃ (S : Set G) (h : F.Tests T S), ∀ a, ∃ P,
        Read.Respects (F.record (F.basic_exact T h) a) P := by
  have legal := ls.legal hm (F.batch T valid).nonempty
  exact (legal_iff _ legal).symm.trans (windows hm valid ls)

end
end QuarterTurns.Numerical

namespace QuarterTurns.Numerical

theorem complete_of_source (encode : Source.Problem ≤₀ Problem)
    (source : LeanWang.CoREHard Source.Problem) : LeanWang.CoREComplete Tiles :=
  ⟨tiles_coRE,fun p hp => ((source p hp).trans encode).trans reduction⟩

theorem undecidable_of_source (encode : Source.Problem ≤₀ Problem)
    (source : LeanWang.CoREHard Source.Problem) : ¬ ComputablePred Tiles :=
  undecidable_of_complete (complete_of_source encode source)

end QuarterTurns.Numerical
