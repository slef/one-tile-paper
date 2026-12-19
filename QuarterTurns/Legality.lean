import QuarterTurns.ReductionMap
import LeanTrominoes.Tiling.Completion.CompletionPrefillComputability

/-! Detect all overlap obstructions by trying just the relative shifts
between cells of the finite motif. Duplicate footprints are allowed. -/
namespace QuarterTurns.Source
open LeanTrominoes (Placement PeriodicRegion Tromino)
open LeanTrominoes.PeriodicTrominoPrefill LeanTrominoes.Computability
open Certificate.PR

abbrev Piece := Placement Unit
abbrev cells (p : Piece) := placementCells .I p
abbrev fp (p : Piece) := p.cells tiles

def lattice (i : Input) (v : Cell) :=
  let R := i.occupiedRegion .I
  R.determinant ∣ R.firstNumerator v ∧ R.determinant ∣ R.secondNumerator v

def fits (i : Input) :=
  ∀ p ∈ i.motif, ∀ q ∈ i.motif, ∀ x ∈ cells p, ∀ y ∈ cells q,
    lattice i (x-y) → Compatible (cells p) ((cells q).map ((x-y) + ·))

theorem lattice_iff {i : Input} (h : (i.occupiedRegion .I).IsFullRank) (v : Cell) :
    lattice i v ↔ ∃ k : Cell, v = repeatOffset i k := by
  have eq := (i.occupiedRegion .I).latticeContains_eq_true_iff h v
  simp only [PeriodicRegion.latticeContains,Bool.and_eq_true,decide_eq_true_eq] at eq
  exact eq.trans ⟨fun ⟨a,b,e⟩ => ⟨(a,b),e⟩,fun ⟨k,e⟩ => ⟨k.1,k.2,e⟩⟩

theorem to_fp (p : Piece) : (cells p).toFinset = fp p := by
  ext c
  exact List.mem_toFinset.trans (mem_placementCells .I p c)

theorem compatible (p q : Piece) (v : Cell) :
    Compatible (cells p) ((cells q).map (v + ·)) ↔
      ∀ c ∈ fp p, c ∈ (fp q).image (v + ·) → fp p = (fp q).image (v + ·) := by
  have e : ((cells q).map (v + ·)).toFinset = (fp q).image (v + ·) := by
    rw [← to_fp]
    ext; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [compatible_iff,to_fp,e]

theorem fits_of_legal {i : Input} (h : Legal i) : fits i := by
  intro p hp q hq x _ y _ diff
  obtain ⟨k,e⟩ := (lattice_iff h.1 _).mp diff
  rw [compatible,e]
  have first : fp p ∈ i.prescribed .I := by
    refine ⟨p,hp,0,0,?_⟩
    ext z
    simp [LeanTrominoes.Cell.add,LeanTrominoes.Cell.scale,fp]
  exact h.2.nonoverlap _ first _ ⟨q,hq,k.1,k.2,rfl⟩

theorem legal_of_fits {i : Input} (h : (i.occupiedRegion .I).IsFullRank)
    (test : fits i) : Legal i := by
  refine ⟨h,fun f hf => ⟨i.prescribed_legal .I hf,fun _ _ => trivial⟩,?_⟩
  rintro f ⟨p,hp,a,b,rfl⟩ g ⟨q,hq,c,d,rfl⟩ z hz hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hw
  let s := repeatOffset i (a,b)
  let t := repeatOffset i (c,d)
  change t + y = s + x at eq
  change (fp p).image (s + ·) = (fp q).image (t + ·)
  have diff : x-y = t-s := by rw [sub_eq_sub_iff_add_eq_add]; exact (add_comm x s).trans eq.symm
  have lat : lattice i (x-y) := by
    rw [diff,lattice_iff h]
    refine ⟨(c-a,d-b),?_⟩
    ext <;> simp [s,t,repeatOffset,LeanTrominoes.Cell.add,LeanTrominoes.Cell.scale] <;> ring
  have E := (compatible p q (x-y)).mp (test p hp q hq x ((mem_placementCells .I p x).mpr hx)
    y ((mem_placementCells .I q y).mpr hy) lat) x hx
    (Finset.mem_image.mpr ⟨y,hy,sub_add_cancel _ _⟩)
  rw [E,Finset.image_image,diff]
  congr 1
  funext u
  simp only [Function.comp_apply]
  abel

theorem legal_iff (i : Input) : Legal i ↔ (i.occupiedRegion .I).IsFullRank ∧ fits i :=
  ⟨fun h => ⟨h.1,fits_of_legal h⟩,fun h => legal_of_fits h.1 h.2⟩

theorem fits_pr : PrimrecPred fits := by
  unfold fits
  apply Certificate.PR.all motif_primrec
  apply Certificate.PR.all (motif_primrec.comp Primrec.snd)
  apply Certificate.PR.all ((placementCells_primrec .I).comp (fst Primrec.snd))
  apply Certificate.PR.all ((placementCells_primrec .I).comp (fst Primrec.snd))
  let Z := Cell × Cell × Piece × Piece × Input
  have shift : Primrec (fun z : Z => z.2.1 - z.1) :=
    cell_sub_primrec.comp (fst Primrec.snd) Primrec.fst
  have h : PrimrecPred (fun z : Z => lattice z.2.2.2.2 (z.2.1 - z.1)) :=
    periodicRegion_latticeArithmetic_primrec.comp
      ((occupiedRegion_primrec .I).comp (snd (snd (snd Primrec.snd)))) shift
  have l : Primrec (fun z : Z => cells z.2.2.2.1) :=
    (placementCells_primrec .I).comp (fst (snd (snd Primrec.snd)))
  have r : Primrec (fun z : Z => (cells z.2.2.1).map ((z.2.1-z.1) + ·)) :=
    Primrec.list_map ((placementCells_primrec .I).comp (fst (snd Primrec.snd)))
      (cell_add_primrec.comp (shift.comp Primrec.fst) Primrec.snd)
  exact (h.not.or (compatible_primrec.comp l r)).of_eq (fun _ => imp_iff_not_or.symm)

theorem legal_pr : PrimrecPred Legal :=
  ((periodicRegion_isFullRank_primrec.comp (occupiedRegion_primrec .I)).and fits_pr).of_eq
    (fun i => (legal_iff i).symm)

open scoped Classical in
theorem reduce_legal (f : Input → Numerical.Data) (hf : Computable f)
    (correct : ∀ i, Legal i → (Lift.Partition 1 (Free i) ↔ Numerical.Problem (f i))) :
    Problem ≤₀ Numerical.Problem := by
  let pick (x : Input × Numerical.Data) := if Legal x.1 then x.2 else Numerical.impossible
  have hp : Primrec pick :=
    Primrec.ite (legal_pr.comp Primrec.fst) Primrec.snd (Primrec.const _)
  refine ⟨_,hp.to_comp.comp (Computable.id.pair hf),?_⟩
  intro i
  change Problem i ↔ Numerical.Problem (pick (i,f i))
  simp only [completion_iff,pick]
  split
  · rename_i h
    rw [and_iff_right h,correct i h]
  · rename_i h
    exact iff_of_false (fun p => h p.1) Numerical.unsat

end QuarterTurns.Source
