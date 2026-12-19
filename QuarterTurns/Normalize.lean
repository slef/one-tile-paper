import QuarterTurns.Effective
import QuarterTurns.BasicTest

/-! Numerical interface to the typed window tests. Reducing entries
before lifting lets the caller supply unordered lists with duplicates. -/
namespace QuarterTurns.Numerical
open Certificate Function Orbit Square Lift Layers
open LeanTrominoes.Computability

abbrev Data := ℕ × ℕ × Deck

def canon (m : ℕ) (x : Cell) : Cell := (x.1 % m,x.2 % m)

def clean (m : ℕ) (L : Deck) : Deck :=
  (L.1.map (canon m),L.2.map fun l => l.map (canon m))

def raw (p : Data) : Input := (p.1,p.2.1,clean p.1 p.2.2)

noncomputable def tile (p : Data) := compile (raw p)

theorem canon_pr : Primrec₂ canon := by
  have rem : Primrec₂ (fun x : ℤ => fun n : ℕ => x % (n : ℤ)) := by
    unfold Primrec₂
    simp only [Int.emod_def]
    exact int_subtract_primrec.comp Primrec.fst
      (int_multiply_primrec.comp (PR.cast Primrec.snd) int_edivNat_primrec)
  exact (rem.comp (PR.fst Primrec.snd) Primrec.fst).pair
    (rem.comp (PR.snd Primrec.snd) Primrec.fst)

theorem clean_pr : Primrec₂ clean := by
  have line : Primrec₂ (fun m (l : Shape) => l.map (canon m)) :=
    Primrec.list_map Primrec.snd (canon_pr.comp (PR.fst Primrec.fst) Primrec.snd)
  exact (line.comp Primrec.fst (PR.fst Primrec.snd)).pair
    (Primrec.list_map (PR.snd Primrec.snd) (line.comp (PR.fst Primrec.fst) Primrec.snd))

theorem tile_comp : Computable tile := by
  have hc : Primrec raw := (PR.cast Primrec.fst).pair
    ((PR.cast (PR.fst Primrec.snd)).pair (clean_pr.comp Primrec.fst (PR.snd Primrec.snd)))
  exact computable.comp hc.to_comp

variable {G A B H I : Type} [AddCommGroup G] (F : Layer G A B H)

theorem canon_eq (x : Cell) : F.π (canon F.m x) = F.π x := by
  symm
  apply (F.same _ _).mpr
  exact ⟨(x.1/F.m,x.2/F.m),by ext <;> simp [canon,Int.emod_add_mul_ediv]⟩

def Represents (l : Shape) (T : Finset G) := ∀ g, g ∈ T ↔ ∃ x ∈ l, F.π x = g

theorem projected (hm : 0 < F.m) (l : Shape) :
    Injective (fun x : Members (l.map (canon F.m)) => F.π x.val) := by
  have h : (0 : ℤ) < F.m := by exact_mod_cast hm
  have inside (x : Members (l.map (canon F.m))) :
      0 ≤ x.val.1 ∧ x.val.1 < F.m ∧ 0 ≤ x.val.2 ∧ x.val.2 < F.m := by
    obtain ⟨y,_,e⟩ := List.mem_map.mp (List.mem_toFinset.mp x.property)
    rw [← e]
    exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h,
      Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩
  intro x y he
  refine Subtype.ext (Mask.small_eq ((F.same _ _).mp he) ?_)
  have := inside x
  have := inside y
  unfold Near
  omega

theorem exact_row (hm : 0 < F.m) {l : Shape} {T : Finset G} (hl : Represents F l T)
    (S : Set G) (k : Fin 4) :
    Exact S (fun x : Members (l.map (canon F.m)) => spin F.turn k (F.π x.val)) ↔
      Exact S (fun t : ↥T => spin F.turn k t.val) := by
  let f : Members (l.map (canon F.m)) → ↥T := fun x => ⟨F.π x.val,by
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp x.property)
    exact (hl _).mpr ⟨y,hy,by rw [← eq,canon_eq]⟩⟩
  have bij : Bijective f := by
    refine ⟨fun _ _ h => projected F hm l (congrArg Subtype.val h),?_⟩
    rintro ⟨g,hg⟩
    obtain ⟨x,hx,rfl⟩ := (hl _).mp hg
    exact ⟨⟨canon F.m x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩,
      Subtype.ext (canon_eq _ _)⟩
  apply forall_congr'
  intro z
  exact (Equiv.ofBijective f bij).existsUnique_congr (fun _ => Iff.rfl)

/-- The only required correspondence is equality of projected sets.
Test order, point order and repetitions are all irrelevant. -/
structure Lists (L : Deck) (T : I → Finset G) : Prop where
  sound : ∀ l ∈ bases L, ∃ i, Represents F l (T i)
  full : ∀ i, ∃ l ∈ bases L, Represents F l (T i)

theorem mem_clean (m : ℕ) (L : Deck) (s : Shape) :
    s ∈ bases (clean m L) ↔ ∃ l ∈ bases L, l.map (canon m) = s := by
  change s ∈ (bases L).map (List.map (canon m)) ↔ _
  exact List.mem_map

variable {F} {L : Deck} {T : I → Finset G}

theorem Lists.nonempty (ls : Lists F L T) (valid : ∀ i, (T i).Nonempty) :
    NonemptyRows (clean F.m L) := by
  intro s hs
  obtain ⟨l,hl,rfl⟩ := (mem_clean _ _ _).mp hs
  obtain ⟨i,hi⟩ := ls.sound _ hl
  obtain ⟨g,hg⟩ := valid i
  obtain ⟨x,hx,_⟩ := (hi _).mp hg
  exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem Lists.correct (ls : Lists F L T) (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty) :
    Tiles (tile (F.m,F.d,L)) ↔ ∃ S : Set G,
      (∀ i k, Exact S (fun t : ↥(T i) => spin F.turn k t.val)) ∧ Partition F.d (F.π ⁻¹' S) := by
  apply (Numerical.correct F hm (by exact_mod_cast F.pos) (ls.nonempty valid)).trans
  apply exists_congr
  intro S
  apply and_congr_left'
  constructor
  · intro test i k
    obtain ⟨l,hl,hi⟩ := ls.full i
    exact (exact_row F hm hi S k).mp (test _ ((mem_clean _ _ _).mpr ⟨l,hl,rfl⟩) k)
  · intro test s hs k
    obtain ⟨l,hl,rfl⟩ := (mem_clean _ _ _).mp hs
    obtain ⟨i,hi⟩ := ls.sound _ hl
    exact (exact_row F hm hi S k).mpr (test i k)

variable [Fintype G] [Nonempty A] [Fintype B] [Nonempty B] [Fintype I]

theorem windows (hm : 0 < F.m) (valid : ∀ i, (T i).Nonempty)
    (ls : Lists F L (F.batch T valid).test) :
    Tiles (tile (F.m,F.d,L)) ↔
      ∃ (S : Set G) (h : F.Tests T S), ∀ a, ∃ P,
        Read.Respects (F.record (F.basic_exact T h) a) P := by
  apply (ls.correct hm (F.batch T valid).nonempty).trans
  exact (F.batch T valid).correct.symm.trans (F.one_tile T valid)

end QuarterTurns.Numerical
