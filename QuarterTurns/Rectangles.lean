import QuarterTurns.Legality

/-! A source problem involving only a finite list of rectangles on a square
torus. A tiling by straight trominoes must respect each membership bit. -/
namespace QuarterTurns.Rectangles
open Source Square Layers Lift LeanTrominoes.PeriodicTrominoPrefill
open LeanTrominoes.Computability Certificate

abbrev Data := ℕ × List Shape

def bit (m : ℕ) (l : Shape) (z : Cell) :=
  (∃ x ∈ l, z.1 ≡ x.1 [ZMOD (m : ℤ)]) ∧ (∃ y ∈ l, z.2 ≡ y.2 [ZMOD (m : ℤ)])

def word (d : Data) (z : Cell) (l : {s // s ∈ d.2}) := bit d.1 l.val z

def Problem (d : Data) : Prop :=
  6 ≤ d.1 ∧ 3 ∣ d.1 ∧ ∃ B, Read.Respects (word d) B

theorem bit_pr : PrimrecPred (fun z : ℕ × Shape × Cell => bit z.1 z.2.1 z.2.2) := by
  unfold bit
  simp only [Int.modEq_iff_dvd]
  apply PrimrecPred.and
  · apply PR.ex (PR.fst Primrec.snd)
    exact int_divides_primrec.comp (PR.cast (PR.fst Primrec.snd))
      (int_subtract_primrec.comp (PR.fst Primrec.fst) (PR.fst (PR.snd (PR.snd Primrec.snd))))
  · apply PR.ex (PR.fst Primrec.snd)
    exact int_divides_primrec.comp (PR.cast (PR.fst Primrec.snd))
      (int_subtract_primrec.comp (PR.snd Primrec.fst) (PR.snd (PR.snd (PR.snd Primrec.snd))))

def period (i : Input) := 6 * (i.occupiedRegion .I).determinant.natAbs

def row (i : Input) (k : Cell) (p : Piece) := repeatedCells .I i k p

def rows (i : Input) : List Shape :=
  (List.range (period i)).flatMap fun a =>
    (List.range (period i)).flatMap fun b =>
      i.motif.map (row i (residue a b))

def data (i : Input) : Data := (period i,rows i)

theorem period_pr : Primrec period := by
  have mag : Primrec Int.natAbs :=
    (intCodeMagnitude_primrec.comp Primrec.encode).of_eq intCodeMagnitude_encode
  exact Primrec.nat_mul.comp (Primrec.const 6)
    (mag.comp (periodicRegion_determinant_primrec.comp (occupiedRegion_primrec .I)))

theorem rows_pr : Primrec rows := by
  apply Primrec.list_flatMap (PR.range period_pr)
  apply Primrec.list_flatMap (PR.range (period_pr.comp Primrec.fst))
  apply Primrec.list_map (motif_primrec.comp (PR.fst Primrec.fst))
  exact (repeatedCells_primrec .I).comp
    ((PR.fst (PR.fst Primrec.fst)).pair
      (PR.residue_pr.comp (PR.snd (PR.fst Primrec.fst)) (PR.snd Primrec.fst))) Primrec.snd

theorem data_pr : Primrec data := period_pr.pair rows_pr

theorem mem_rows (i : Input) (l : Shape) :
    l ∈ rows i ↔ ∃ a < period i, ∃ b < period i,
      ∃ p ∈ i.motif, row i (residue a b) p = l := by
  simp only [rows,List.mem_flatMap,List.mem_range,List.mem_map]

theorem size {i : Input} (h : Legal i) : 6 ≤ period i ∧ 3 ∣ period i := by
  have := Int.natAbs_pos.mpr h.1
  exact ⟨by unfold period; omega,dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _⟩

theorem rectangular (i : Input) (k : Cell) (p : Piece) (z : Cell) :
    bit (period i) (row i k p) z ↔ ∃ x ∈ row i k p, Aligned (period i) z x := by
  constructor
  · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj⟩ := (member p u).mp ((mem_placementCells .I p u).mp hu)
    obtain ⟨l,hl⟩ := (member p v).mp ((mem_placementCells .I p v).mp hv)
    subst u v
    cases e : (center p).1
    · refine ⟨_,List.mem_map.mpr ⟨_,hu,rfl⟩,(aligned_iff _ _ _).mpr ⟨ex,?_⟩⟩
      simpa [LeanTrominoes.Cell.add,barPoint,e] using ey
    · refine ⟨_,List.mem_map.mpr ⟨_,hv,rfl⟩,(aligned_iff _ _ _).mpr ⟨?_,ey⟩⟩
      simpa [LeanTrominoes.Cell.add,barPoint,e] using ex
  · rintro ⟨x,hx,e⟩
    obtain ⟨a,b⟩ := (aligned_iff _ _ _).mp e
    exact ⟨⟨x,hx,a⟩,x,hx,b⟩

variable {i : Input}

theorem square (h : Legal i) (u : Cell) :
    ∃ k, (period i : ℤ) • u = repeatOffset i k := by
  let R := i.occupiedRegion .I
  have div : R.determinant ∣ (period i : ℤ) := by
    change R.determinant ∣ ((6 * R.determinant.natAbs : ℕ) : ℤ)
    rw [Nat.cast_mul,Int.natCast_natAbs]
    apply dvd_mul_of_dvd_right
    rcases le_total 0 R.determinant with e|e
    · rw [abs_of_nonneg e]
    · rw [abs_of_nonpos e]; exact dvd_neg.mpr (dvd_refl _)
  apply (lattice_iff h.1 _).mp
  change R.determinant ∣ R.firstNumerator _ ∧ R.determinant ∣ R.secondNumerator _
  constructor
  · apply div.trans
    refine ⟨R.firstNumerator u,?_⟩
    simp [LeanTrominoes.PeriodicRegion.firstNumerator]; ring
  · apply div.trans
    refine ⟨R.secondNumerator u,?_⟩
    simp [LeanTrominoes.PeriodicRegion.secondNumerator]; ring

theorem add_offset (i : Input) (k l : Cell) :
    repeatOffset i (k+l) = repeatOffset i k + repeatOffset i l := by
  ext <;> simp [repeatOffset,LeanTrominoes.Cell.add,LeanTrominoes.Cell.scale] <;> ring

theorem point (i : Input) (k : Cell) (p : Piece) (z : Cell) :
    z ∈ row i k p ↔ ∃ x ∈ fp p, repeatOffset i k + x = z := by
  simp only [row,repeatedCells,List.mem_map,mem_placementCells]
  rfl

theorem orbit (h : Legal i) (l : {s // s ∈ (data i).2}) (z : Cell)
    (hz : word (data i) z l) :
    ∃ f ∈ i.prescribed .I, z ∈ f ∧ ∀ w ∈ f, word (data i) w l := by
  obtain ⟨a,_,b,_,p,hp,e⟩ := (mem_rows i l.val).mp l.property
  let k := residue a b
  have eq (w : Cell) : word (data i) w l ↔ ∃ x ∈ row i k p, Aligned (period i) w x := by
    change bit (period i) l.val w ↔ _
    rw [← e,rectangular]
  obtain ⟨x,hx,u,rfl⟩ := (eq z).mp hz
  obtain ⟨v,hv,rfl⟩ := (point _ _ _ _).mp hx
  obtain ⟨t,ht⟩ := square h u
  refine ⟨(fp p).image (repeatOffset i (k+t) + ·),⟨p,hp,(k+t).1,(k+t).2,rfl⟩,
    Finset.mem_image.mpr ⟨v,hv,?_⟩,?_⟩
  · rw [add_offset,← ht]; abel
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    refine (eq _).mpr ⟨_,(point _ _ _ _).mpr ⟨v,hv,rfl⟩,u,?_⟩
    rw [add_offset,← ht]; abel

theorem representative (h : Legal i) (k : Cell) :
    ∃ a < period i, ∃ b < period i,
      Aligned (period i) (repeatOffset i k) (repeatOffset i (residue a b)) := by
  have pos : 0 < (period i : ℤ) := by have := (size h).1; omega
  let m := (period i : ℤ)
  let a := (k.1 % m).toNat
  let b := (k.2 % m).toNat
  have ha := Int.emod_nonneg k.1 pos.ne'
  have hb := Int.emod_nonneg k.2 pos.ne'
  have la := Int.emod_lt_of_pos k.1 pos
  have lb := Int.emod_lt_of_pos k.2 pos
  refine ⟨a,by unfold a m; omega,b,by unfold b m; omega,repeatOffset i (k.1/m,k.2/m),?_⟩
  have eq : k = residue a b + m • (k.1/m,k.2/m) := by
    ext <;> simp [residue,a,b,m,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,
      Int.emod_add_mul_ediv]
  conv => lhs; rw [eq,add_offset]
  congr 1
  ext <;> simp [m,repeatOffset,LeanTrominoes.Cell.add,LeanTrominoes.Cell.scale] <;> ring

theorem free_iff (h : Legal i) (z : Cell) :
    z ∈ Free i ↔ word (data i) z = fun _ => False := by
  change z ∉ (i.occupiedRegion .I).carrier ↔ _
  rw [← occupied_eq_carrier]
  constructor
  · intro hn
    funext l
    apply propext
    exact iff_false_intro fun hz => by
      obtain ⟨f,hf,mem,_⟩ := orbit h l z hz
      exact hn ⟨f,hf,mem⟩
  · rintro e ⟨f,⟨p,hp,c,d,rfl⟩,hz⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,b,hb,u,hu⟩ := representative h (c,d)
    let k := residue a b
    let l : {s // s ∈ (data i).2} :=
      ⟨row i k p,(mem_rows _ _).mpr ⟨a,ha,b,hb,p,hp,rfl⟩⟩
    have no := congrFun e l
    have yes : word (data i) (repeatOffset i (c,d) + v) l := by
      apply (rectangular _ k p _).mpr
      refine ⟨_,(point _ _ _ _).mpr ⟨v,hv,rfl⟩,u,?_⟩
      rw [hu]; unfold k; abel
    exact no.mp yes

theorem constant (h : Legal i) (f : Finset Cell) (hf : f ∈ i.prescribed .I)
    (x : Cell) (hx : x ∈ f) (y : Cell) (hy : y ∈ f) : word (data i) x = word (data i) y := by
  funext l
  have move (s t : Cell) (hs : s ∈ f) (ht : t ∈ f) (hw : word (data i) s l) :
      word (data i) t l := by
    obtain ⟨g,hg,hsg,all⟩ := orbit h l s hw
    exact all t ((h.2.nonoverlap f hf g hg s hs hsg) ▸ ht)
  exact propext ⟨move x y hx hy,move y x hy hx⟩

theorem correct (h : Legal i) : Source.Problem i ↔ Problem (data i) := by
  rw [common_vertex i _ _ (free_iff h) (constant h),and_iff_right h]
  exact ((and_iff_right (size h).1).trans (and_iff_right (size h).2)).symm

open scoped Classical
noncomputable def encode (i : Input) : Data := if Legal i then data i else (0,[])

theorem encode_pr : Primrec encode :=
  Primrec.ite legal_pr data_pr (Primrec.const _)

theorem reduction : Source.Problem ≤₀ Problem := by
  refine ⟨encode,encode_pr.to_comp,fun i => ?_⟩
  unfold encode
  split
  · rename_i h; exact correct h
  · rename_i h
    exact iff_of_false (fun p => h ((completion_iff i).mp p).1) (fun p => (by decide : ¬6 ≤ 0) p.1)

theorem hard (source : LeanWang.CoREHard Source.Problem) : LeanWang.CoREHard Problem :=
  fun p hp => (source p hp).trans reduction

theorem undecidable (encode : Problem ≤₀ Numerical.Problem)
    (source : LeanWang.CoREHard Source.Problem) : ¬ ComputablePred Tiles :=
  Numerical.undecidable_of_source (reduction.trans encode) source

end QuarterTurns.Rectangles
