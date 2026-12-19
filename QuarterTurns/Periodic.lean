import QuarterTurns.Combine

/-! Fully periodic witnesses in the reverse direction of Section 1.
We use a positive common square period. It survives the change of scale. -/
namespace QuarterTurns.Periodic
open Function Square Lift Reduction
open scoped Classical
variable {K : Type} {n : ℤ}

def Repeats (n : ℤ) (P : Set (K × Cell)) :=
  ∀ k x v, (k,x+n • v) ∈ P ↔ (k,x) ∈ P

def Tiling (n : ℤ) (T : Shape) :=
  ∃ P : Set (ℕ × Cell), Repeats n P ∧ ∀ z, ∃! p, p ∈ P ∧ Covers T p z

def Bars (n d : ℤ) (E : Set Cell) :=
  ∃ A : Set (Bool × Cell), Repeats n A ∧ Injective (points d A) ∧ Set.range (points d A) = E

def Period (n : ℤ) (X : Config) := ∀ k x v, X (k,x+n • v) = X (k,x)

private theorem normalize_add (k : ℕ) (x v : Cell) :
    normalize (k,x+v) = ((normalize (k,x)).1,(normalize (k,x)).2+v) := by
  match k with
  | 0 | 1 | 2 | _+3 => simp [normalize,sub_add_eq_add_sub]

theorem normalize_period {P : Set (ℕ × Cell)} (h : Repeats n P) :
    Repeats n (normalize '' {p | p ∈ P ∧ p.1 < 4}) := by
  have step (k : Bool) (x v : Cell) (hx : (k,x) ∈ normalize '' {p | p ∈ P ∧ p.1 < 4}) :
      (k,x+n • v) ∈ normalize '' {p | p ∈ P ∧ p.1 < 4} := by
    obtain ⟨⟨j,y⟩,⟨hy,hj⟩,eq⟩ := hx
    refine ⟨(j,y+n • v),⟨(h j y v).mpr hy,hj⟩,?_⟩
    rw [normalize_add,eq]
  intro k x v
  refine ⟨fun hx => ?_,step k x v⟩
  simpa using step k _ (-v) hx

variable {A : Type} [Fintype A] {M : Mask A} {X : Config}

theorem count_shift (h : Period n X) (U : Table) (m : ℤ) (z v : Cell) :
    count U m X (z+n • v) = count U m X z := by
  unfold count
  apply Finset.sum_congr rfl
  intro p _
  rw [add_sub_right_comm,h]

/-- A common hole-free patch as large as a period cell forces the original
periodic configuration to be hole-free everywhere. -/
theorem full (hn : 0 < n) (h : M.Valid X) (per : Period n X) :
    ∀ a z, ∑ b, count (M.U a) M.m X (z-M.Q b) = 1 := by
  let R := Finset.Ico (0 : ℤ) n
  obtain ⟨t,ht⟩ := Packing.common_patch M.W M.Q (fun a => count (M.U a) M.m X)
    (fun a z => ⟨count_nonneg _ _ _ _,h.bound a z⟩) h h.pack (R ×ˢ R)
  intro a z
  let u := z-t
  let x : Cell := (u.1 % n,u.2 % n)
  let v : Cell := (u.1 / n,u.2 / n)
  have hx : x ∈ R ×ˢ R := Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩,
     Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩⟩
  have e : x + n • v = u := by ext <;> simp [x,v,Int.emod_add_mul_ediv]
  refine Eq.trans ?_ (ht x hx a)
  apply Finset.sum_congr rfl
  intro b _
  have eq : z-M.Q b = t+x-M.Q b+n • v := by
    rw [add_sub_right_comm,add_assoc,e]
    unfold u
    abel
  rw [eq,count_shift per]

theorem decode (hn : 0 < n) (h : M.Valid X) (per : Period n X) :
    ∃ Z, M.Common Z ∧ Period n Z := by
  obtain ⟨y,hy⟩ := M.extract X h (full hn h per)
  refine ⟨_,hy,fun k x v => ?_⟩
  change X (k,y + M.m • (x+n • v)) = X (k,y + M.m • x)
  rw [smul_add,smul_comm M.m n,← add_assoc,per]

theorem packed {S : Shape} {L : A → Shape} {d : ℤ} (assembly : Assembled M L S)
    (bars : ∀ a, HasBars (M.U a) (L a) d) (symmetry : Invariant S) (hn : 0 < n)
    (h : Tiling n (triple S (M.m*d))) : ∃ Z, M.Common Z ∧ Period n Z := by
  obtain ⟨P,hP,h⟩ := h
  have pair := map_cover_on normalize (fun a => a.1 < 4) (fun _ _ hp => hp.1)
    (normalize_correct symmetry (M.m*d)) P h
  have valid := Mask.valid_of_pair assembly bars _ pair
  apply decode hn valid
  intro k x v
  simp only [normalize_period hP k x v]

theorem common (p : Plan) (hn : 0 < n) (h : Tiling n p.tile) :
    ∃ Z, p.mask.Common Z ∧ Period n Z :=
  packed (assemble_correct p.mask p.lifts p.order p.enumerates) p.bars p.symmetry hn h

theorem extract_bars (p : Plan) (hn : 0 < n) (h : Tiling n p.tile) :
    ∃ S : Set p.G, (∀ i, Exact S (p.π ∘ p.tests.original i)) ∧ Bars n p.d (p.π ⁻¹' S) := by
  obtain ⟨X,hX,hper⟩ := common p hn h
  have orig (i : p.I) : Equation p.d (Occupied X) (p.tests.original i) := by
    obtain ⟨a,⟨D⟩⟩ := p.lifted.original i
    exact (table_iff D X).mp (hX a)
  have moved (b : Cell) (hb : b ∈ p.tests.basis) : Equation p.d (Occupied X) (p.tests.moved b) := by
    obtain ⟨a,⟨D⟩⟩ := p.lifted.modified b hb
    exact (table_iff D X).mp (hX a)
  have inj := no_repetition p.tests.entry (orig p.tests.special)
  have sim : p.tests.Simultaneous (Set.range (points p.d (Occupied X))) :=
    ⟨fun i => (equation_iff inj _).mp (orig i),
      fun b hb => (equation_iff inj _).mp (moved b hb)⟩
  obtain ⟨S,eq,hS⟩ := (p.tests.factor p.onto _).mp sim
  exact ⟨S,hS,Occupied X,fun k x v => by simp [Occupied,hper k x v],inj,eq⟩

theorem combine (B : Batch) (hn : 0 < n) (h : Tiling n B.plan.tile) :
    ∃ S : Set B.G, (∀ i k, Exact S (fun t : ↥(B.test i) => Orbit.spin B.ρ k t.val)) ∧
      Bars n B.d (B.π ⁻¹' S) := by
  obtain ⟨S,hS,hb⟩ := extract_bars B.plan hn h
  refine ⟨S,fun i k => ?_,hb⟩
  rw [← B.proj_original]
  exact hS (i,k)

/-- Two independent period vectors give a positive common square period. -/
theorem square_period {P : Set (K × Cell)} {u v : Cell}
    (hu : ∀ k x, (k,x+u) ∈ P ↔ (k,x) ∈ P)
    (hv : ∀ k x, (k,x+v) ∈ P ↔ (k,x) ∈ P)
    (indep : u.1*v.2-u.2*v.1 ≠ 0) : ∃ n : ℤ, 0 < n ∧ Repeats n P := by
  let m := u.1*v.2-u.2*v.1
  have det : Repeats m P := by
    intro k x w
    let H := Periods {z | (k,z) ∈ P}
    have a : u ∈ H := by
      intro y
      simpa using hu k (y-u)
    have b : v ∈ H := by
      intro y
      simpa using hv k (y-v)
    have e : m • w = (v.2*w.1-v.1*w.2) • u + (u.1*w.2-u.2*w.1) • v := by
      ext <;> simp [m] <;> ring
    have mem : m • w ∈ H := e.symm ▸ H.add_mem (H.zsmul_mem a _) (H.zsmul_mem b _)
    simpa using mem (x+m • w)
  rcases lt_or_gt_of_ne indep with h|h
  · exact ⟨-m,neg_pos.mpr h,fun k x w => by simpa using det k x (-w)⟩
  · exact ⟨m,h,det⟩

variable {α β : Type} {d : ℤ} {E : Set Cell} {c : α → Cell → β}

theorem chart_affine (C : Read.Chart d E c) (a : α) (b : β) (x v : Cell) :
    C.coord (a,b,x+v) = C.coord (a,b,x) + d • v := by
  have inc (z : Cell) (k : Bool) (j : Fin 3) := C.step a b k z j
  have row (i : ℤ) : C.coord (a,b,x+(i,0)) = C.coord (a,b,x) + d • ((i,0) : Cell) := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => simp [show ((0,0) : Cell) = 0 by rfl]
    | succ i _ ih =>
      have h := inc (x+(i,0)) false 2
      simp only [barPoint,Bool.false_eq_true,↓reduceIte] at h
      rw [show ((i+1,0) : Cell) = (i,0) + ((1,0) : Cell) by simp,← add_assoc,smul_add,
        ← add_assoc,← ih]
      simpa using h.symm
    | pred i _ ih =>
      have h := inc (x+(i,0)) false 0
      rw [show ((i-1,0) : Cell) = (i,0) + ((-1,0) : Cell) by simp [sub_eq_add_neg],
        ← add_assoc,smul_add,← add_assoc,← ih]
      simpa [barPoint] using h.symm
  rcases v with ⟨i,j⟩
  induction j using Int.inductionOn' (b := 0) with
  | zero => exact row i
  | succ j _ ih =>
    have h := inc (x+(i,j)) true 2
    rw [show ((i,j+1) : Cell) = (i,j) + ((0,1) : Cell) by simp,← add_assoc,smul_add,
      ← add_assoc,← ih]
    simpa [barPoint] using h.symm
  | pred j _ ih =>
    have h := inc (x+(i,j)) true 0
    rw [show ((i,j-1) : Cell) = (i,j) + ((0,-1) : Cell) by simp [sub_eq_add_neg],
      ← add_assoc,smul_add,← add_assoc,← ih]
    simpa [barPoint] using h.symm

theorem read (C : Read.Chart d E c) (h : Bars n d E) (a : α) :
    ∃ B, Repeats n B ∧ Read.Respects (c a) B := by
  obtain ⟨A,hA,inj,eq⟩ := h
  refine ⟨Read.project C A a,?_,Read.projected C A inj eq a⟩
  intro k x v
  simp only [Read.project,Set.mem_ofPred_eq,chart_affine C a _ x (n • v),smul_comm d n,hA k _ (d • v)]

end QuarterTurns.Periodic
