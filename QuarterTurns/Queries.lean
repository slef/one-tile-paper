import QuarterTurns.Preserve

/-! Generating the numerical reduction from bounded membership queries.
Each test is specified by its predicate on the canonical square of cells.
The input type can include precomputed parameters for the queries. -/
namespace QuarterTurns.Queries
open Function Certificate Numerical Layers

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def collect (n : ℕ) (f : ℕ → List Y) : List Y :=
  Nat.rec [] (fun i l => f i ++ l) n

omit [Primcodable Y] in
theorem mem_collect (n : ℕ) (f : ℕ → List Y) (y : Y) :
    y ∈ collect n f ↔ ∃ i < n, y ∈ f i := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    change y ∈ f n ++ collect n f ↔ _
    rw [List.mem_append,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = n
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨i,by omega,h⟩

theorem collect_comp {n : X → ℕ} {f : X → ℕ → List Y}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => collect (n x) (f x)) :=
  Computable.nat_rec (h := fun x p => f x p.1 ++ p.2) hn (Computable.const [])
    (Primrec.list_append.to_comp.comp
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))

structure Program (X : Type) [Primcodable X] where
  modulus : X → ℕ
  spacing : X → ℕ
  extra : X → ℕ
  test : X × ℕ × Cell → Bool
  modulus_comp : Computable modulus
  spacing_comp : Computable spacing
  extra_comp : Computable extra
  test_comp : Computable test

namespace Program
variable (P : Program X)

def line (x : X) (i : ℕ) := collect (P.modulus x) fun a =>
  collect (P.modulus x) fun b =>
    bif P.test (x,i,residue a b) then [residue a b] else []

def deck (x : X) : Deck := (P.line x 0,collect (P.extra x) fun j => [P.line x (j+1)])

def data (x : X) : Data := (P.modulus x,P.spacing x,P.deck x)

noncomputable def tile (x : X) := output (P.data x)

theorem line_comp : Computable₂ P.line := by
  apply collect_comp (P.modulus_comp.comp Computable.fst)
  unfold Computable₂
  apply collect_comp (P.modulus_comp.comp (Computable.fst.comp Computable.fst))
  unfold Computable₂
  have x : Computable (fun z : ((X × ℕ) × ℕ) × ℕ => z.1.1) :=
    Computable.fst.comp Computable.fst
  have v : Computable (fun z : ((X × ℕ) × ℕ) × ℕ => residue z.1.2 z.2) :=
    PR.residue_pr.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  exact Computable.cond (P.test_comp.comp
    ((Computable.fst.comp x).pair ((Computable.snd.comp x).pair v)))
    (Computable.list_cons.comp v (Computable.const [])) (Computable.const [])

theorem deck_comp : Computable P.deck :=
  (P.line_comp.comp Computable.id (Computable.const 0)).pair
    (collect_comp P.extra_comp (Computable.list_cons.comp
      (P.line_comp.comp Computable.fst (Primrec.nat_add.to_comp.comp Computable.snd
        (Computable.const 1))) (Computable.const [])))

theorem data_comp : Computable P.data :=
  P.modulus_comp.pair (P.spacing_comp.pair P.deck_comp)

theorem computable : Computable P.tile := output_comp.comp P.data_comp

theorem mem_line (x : X) (i : ℕ) (v : Cell) :
    v ∈ P.line x i ↔ (0 ≤ v.1 ∧ v.1 < P.modulus x ∧ 0 ≤ v.2 ∧ v.2 < P.modulus x) ∧
      P.test (x,i,v) = true := by
  simp only [line,mem_collect]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    cases e : P.test (x,i,residue a b) <;> simp [e] at h
    subst v
    exact ⟨by simp [residue,ha,hb],e⟩
  · rintro ⟨h,hv⟩
    refine ⟨v.1.toNat,by omega,v.2.toNat,by omega,?_⟩
    have e : residue v.1.toNat v.2.toNat = v := by simp [residue,Prod.ext_iff]; omega
    simp [e,hv]

theorem mem_deck (x : X) (l : Shape) :
    l ∈ bases (P.deck x) ↔ ∃ i ≤ P.extra x, P.line x i = l := by
  simp only [deck,bases,List.mem_cons,mem_collect,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · exact ⟨i+1,hi,rfl⟩
  · rintro ⟨_|i,hi,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,hi,rfl⟩

variable {G A B H I : Type} [AddCommGroup G] {F : Layer G A B H}
    {x : X} {T : I → Finset G}

/-- A program need only answer queries on the fundamental square.
The test enumeration can repeat tests. -/
structure Describes (x : X) (F : Layer G A B H) (T : I → Finset G) where
  size : P.modulus x = F.m
  spacing : P.spacing x = F.d
  positive : 0 < F.m
  index : Fin (P.extra x + 1) → I
  covers : Surjective index
  answers : ∀ i v, 0 ≤ v.1 → v.1 < (F.m : ℤ) → 0 ≤ v.2 → v.2 < (F.m : ℤ) →
    (P.test (x,i.val,v) = true ↔ F.π v ∈ T (index i))

variable {P} (h : P.Describes x F T)
include h

theorem Describes.rep (i : Fin (P.extra x + 1)) :
    Represents F (P.line x i.val) (T (h.index i)) := by
  intro g
  constructor
  · intro hg
    obtain ⟨v,rfl⟩ := F.onto g
    have hm : (0 : ℤ) < F.m := by exact_mod_cast h.positive
    let u := canon F.m v
    have a : 0 ≤ u.1 := Int.emod_nonneg _ hm.ne'
    have b : u.1 < (F.m : ℤ) := Int.emod_lt_of_pos _ hm
    have c : 0 ≤ u.2 := Int.emod_nonneg _ hm.ne'
    have d : u.2 < (F.m : ℤ) := Int.emod_lt_of_pos _ hm
    refine ⟨u,(P.mem_line _ _ _).mpr ⟨by rw [h.size]; exact ⟨a,b,c,d⟩,?_⟩,canon_eq F v⟩
    exact (h.answers i u a b c d).mpr (by rw [show F.π u = F.π v from canon_eq _ _]; exact hg)
  · rintro ⟨v,hv,rfl⟩
    rw [P.mem_line,h.size] at hv
    exact (h.answers i v hv.1.1 hv.1.2.1 hv.1.2.2.1 hv.1.2.2.2).mp hv.2

theorem Describes.lists : Lists F (P.deck x) T where
  sound := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := (P.mem_deck _ _).mp hl
    exact ⟨_,h.rep ⟨i,Nat.lt_succ_of_le hi⟩⟩
  full := by
    intro i
    obtain ⟨j,rfl⟩ := h.covers i
    exact ⟨_,(P.mem_deck _ _).mpr ⟨j.val,Nat.le_of_lt_succ j.isLt,rfl⟩,h.rep j⟩

theorem Describes.correct (valid : ∀ i, (T i).Nonempty) :
    Tiles (P.tile x) ↔ ∃ S : Set G,
      (∀ i k, Lift.Exact S (fun t : ↥(T i) => Orbit.spin F.turn k t.val)) ∧
        Lift.Partition F.d (F.π ⁻¹' S) := by
  rw [tile,data,h.size,h.spacing,output,sanitize,ite_eq_left (h.lists.legal h.positive valid)]
  exact h.lists.correct h.positive valid

omit h
variable [Fintype G] [Nonempty A] [Fintype B] [Nonempty B] [Fintype I]

theorem windows (valid : ∀ i, (T i).Nonempty)
    (desc : P.Describes x F (F.batch T valid).test) :
    Tiles (P.tile x) ↔ ∃ (S : Set G) (tests : F.Tests T S), ∀ a, ∃ U,
      Read.Respects (F.record (F.basic_exact T tests) a) U := by
  rw [tile,output_correct,data,desc.size,desc.spacing]
  exact problem_iff_windows desc.positive valid desc.lists

theorem periodic (valid : ∀ i, (T i).Nonempty)
    (desc : P.Describes x F (F.batch T valid).test)
    {n : ℤ} (hn : 0 < n) (per : Periodic.Tiling n (P.tile x)) :
    ∃ (S : Set G) (tests : F.Tests T S), ∀ a, ∃ U,
      Periodic.Repeats n U ∧ Read.Respects (F.record (F.basic_exact T tests) a) U := by
  rw [tile,data,desc.size,desc.spacing] at per
  exact periodic_windows desc.positive valid desc.lists hn per

end Program
end QuarterTurns.Queries
