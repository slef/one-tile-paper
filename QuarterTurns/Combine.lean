import QuarterTurns.Compiler
import QuarterTurns.Representatives
import QuarterTurns.Spread

/-! Section 1. Starting with an arbitrary finite quotient and nonempty
tests, build every ingredient of Plan. All four rotations of each test
are imposed on the same unknown subset of the quotient. -/

namespace QuarterTurns
open Function Square Reduction Lift Orbit Spread

structure Batch where
  G : Type
  [group : AddCommGroup G]
  [finiteG : Fintype G]
  π : Cell →+ G
  surj : Surjective π
  ρ : G → G
  compat : ∀ x, π (J x) = ρ (π x)
  I : Type
  [finiteI : Fintype I]
  first : I
  test : I → Finset G
  nonempty : ∀ i, (test i).Nonempty
  d : ℤ
  positive : 0 < d

attribute [instance] Batch.group Batch.finiteG Batch.finiteI

namespace Batch
noncomputable section
open scoped Classical
variable (B : Batch)

def Feasible : Prop :=
  ∃ S : Set B.G, (∀ i k, Exact S (fun t : ↥(B.test i) => spin B.ρ k t.val)) ∧
    Partition B.d (B.π ⁻¹' S)

theorem cycleJ : Cycle J := by intro x; simp [J]

theorem project_spin (k : Fin 4) (x : Cell) :
    B.π (spin J k x) = spin B.ρ k (B.π x) := by
  fin_cases k <;> simp [spin,B.compat]

def pick (i : B.I) : ↥(B.test i) :=
  ⟨(B.nonempty i).choose,(B.nonempty i).choose_spec⟩

def rep (g : B.G) : Cell := (B.surj g).choose

theorem section_eq (g : B.G) : B.π (B.rep g) = g := (B.surj g).choose_spec

def raw (i : B.I) (t : ↥(B.test i)) := scale (bound B.G) B.d • B.rep t.val

def family : Family B.π (B.I × Fin 4) where
  idx := fun p => ↥(B.test p.1)
  finite := fun _ => inferInstance
  original := fun p t => spin J p.2 (B.raw p.1 t)
  special := (B.first,0)
  entry := B.pick B.first
  basis := basis B.π
  spans := spans B.π

theorem proj_original (i : B.I) (k : Fin 4) :
    B.π ∘ B.family.original (i,k) = (fun t : ↥(B.test i) => spin B.ρ k t.val) := by
  funext t
  change B.π (spin J k (B.raw i t)) = _
  simp only [project_spin,raw,projects,section_eq]

theorem finite_iff : B.family.FiniteTests B.d ↔ B.Feasible := by
  unfold Family.FiniteTests Feasible
  apply exists_congr
  intro S
  apply and_congr_left'
  rw [Prod.forall]
  simp_rw [proj_original]
  rfl

abbrev Shift := ↥(finite_basis B.π).toFinset
abbrev Colour := B.I × Option B.Shift × Fin 4

instance : Nonempty B.Colour := ⟨B.first,none,0⟩

def next (c : B.Colour) : B.Colour := (c.1,c.2.1,c.2.2+1)

theorem cycle : Cycle B.next := by
  rintro ⟨i,z,k⟩
  simp [next,Prod.ext_iff]; omega

def tweak (c : B.Colour) (t : ↥(B.test c.1)) : Cell :=
  if t = B.pick c.1 then (c.2.1.map Subtype.val).getD 0 else 0

theorem tweak_spec (c : B.Colour) (t : ↥(B.test c.1)) : B.tweak c t ∈ basis B.π := by
  have zero : (0 : Cell) ∈ basis B.π := by
    have := bound_pos B.G
    exact ⟨map_zero _,by simp [Near]; omega⟩
  unfold tweak
  split
  · cases c.2.1 with
    | none => exact zero
    | some b => exact (finite_basis B.π).mem_toFinset.mp b.property
  · exact zero

def row (c : B.Colour) (t : ↥(B.test c.1)) : Cell :=
  spin J c.2.2 (B.raw c.1 t + B.tweak c t)

theorem row_safe (c : B.Colour) : Safe (bound B.G) B.d (B.row c) := by
  apply safe_spin (s := fun t => B.raw c.1 t + B.tweak c t)
  refine ⟨fun t => B.rep t.val,?_,B.tweak c,fun t => (B.tweak_spec c t).2,fun _ => rfl⟩
  exact ((show LeftInverse B.π B.rep from B.section_eq).injective.comp Subtype.val_injective)

theorem project_row (c : B.Colour) :
    B.π ∘ B.row c = B.π ∘ B.family.original (c.1,c.2.2) := by
  funext t
  change B.π (spin J _ (B.raw _ t + B.tweak c t)) = B.π (spin J c.2.2 (B.raw c.1 t))
  rw [project_spin,project_spin,map_add,(B.tweak_spec c t).1,add_zero]

theorem row_original (i : B.I) (k : Fin 4) :
    B.row (i,none,k) = B.family.original (i,k) := by
  funext t
  change spin J k (B.raw i t + B.tweak (i,none,k) t) = spin J k (B.raw i t)
  simp [tweak]

theorem row_modified (b : B.Shift) :
    B.row (B.first,some b,0) = B.family.moved b.val := by
  funext t
  by_cases h : t = B.pick B.first <;> simp [row,Family.moved,family,spin,tweak,h]

theorem row_next (c : B.Colour) (t : ↥(B.test c.1)) :
    B.row (B.next c) t = J (B.row c t) := by
  change spin J (c.2.2+1) (B.raw c.1 t + B.tweak c t) = _
  exact step cycleJ _ _

def tab (c : B.Colour) := table B.d (B.row c)

theorem both (c : B.Colour) (k : Bool) : ∃ p, (k,p) ∈ B.tab c := by
  let : Nonempty ↥(B.test c.1) := ⟨B.pick c.1⟩
  exact Spread.both _ _ _

theorem direct (c : B.Colour) : Nonempty (Direct B.d (B.row c) (B.tab c)) :=
  realizes (B.row_safe c) (bound_pos B.G) B.positive

abbrev Site := Grid (size B.Colour)

def seeds : B.Site → Seed B.Colour := (exists_cover B.next B.cycle).choose

theorem covers : CoversAll (size_pos B.Colour) B.next B.seeds :=
  (exists_cover B.next B.cycle).choose_spec

def colour (a : B.Site) := label (size_pos B.Colour) B.next B.seeds (point a)

theorem all_colours : Surjective B.colour :=
  Orbit.onto _ _ _ B.covers

def packed : Mask B.Site :=
  mask _ _ _ B.covers B.tab B.both

theorem realization : Realizes B.family B.packed B.d := by
  constructor
  · rintro ⟨i,k⟩
    obtain ⟨a,ha⟩ := B.all_colours (i,none,k)
    refine ⟨a,?_⟩
    change Nonempty (Direct B.d _ (B.tab (B.colour a)))
    rw [ha,← B.row_original]
    exact B.direct _
  · intro b hb
    let s : B.Shift := ⟨b,(finite_basis B.π).mem_toFinset.mpr hb⟩
    obtain ⟨a,ha⟩ := B.all_colours (B.first,some s,0)
    refine ⟨a,?_⟩
    change Nonempty (Direct B.d (B.family.moved s.val) (B.tab (B.colour a)))
    rw [ha,← B.row_modified]
    exact B.direct _
  · intro a
    let c := B.colour a
    exact ⟨(c.1,c.2.2),B.row c,B.project_row c,B.direct c⟩

def lifts (a : B.Site) := shape (B.row (B.colour a))

theorem rotation (a : B.Site) :
    ∃ b, B.packed.W b = D (B.packed.W a) ∧ ∀ x ∈ B.lifts a, J x ∈ B.lifts b := by
  let b := index (size_pos B.Colour) (D (point a))
  have h := representative (size_pos B.Colour) B.next B.seeds (D (point a))
  have e := rotate (size_pos B.Colour) B.next B.seeds B.cycle (point a)
  have hc : B.colour b = B.next (B.colour a) := h.2.trans e.2
  refine ⟨b,h.1.trans e.1,fun x hx => ?_⟩
  unfold lifts at *
  rw [hc]
  obtain ⟨t,rfl⟩ := (mem_shape _).mp hx
  exact (mem_shape _).mpr ⟨t,B.row_next _ _⟩

def plan : Plan where
  G := B.G
  π := B.π
  onto := B.surj
  I := B.I × Fin 4
  tests := B.family
  basisFinite := finite_basis B.π
  A := B.Site
  mask := B.packed
  d := B.d
  positive := B.positive
  lifted := B.realization
  lifts := B.lifts
  bars := fun _ => Spread.bars _ _
  rotate := B.rotation
  order := Finset.univ.toList
  enumerates := by simp

theorem correct : Tiles B.plan.tile ↔ B.Feasible :=
  B.plan.correct.trans B.finite_iff

theorem nonempty_tile : B.plan.tile ≠ [] := by
  obtain ⟨a,_⟩ := B.all_colours (B.first,none,0)
  let t := B.pick (B.colour a).1
  let x := B.row (B.colour a) t
  have hx : x ∈ B.lifts a := (mem_shape x).mpr ⟨t,rfl⟩
  have h := (assemble_correct B.plan.mask B.plan.lifts B.plan.order B.plan.enumerates
    (B.packed.W a + B.packed.m • x)).mpr ⟨a,x,hx,rfl⟩
  have mem : B.packed.W a + B.packed.m • x ∈ B.plan.tile :=
    List.mem_flatMap.mpr ⟨_,h,List.mem_cons_self⟩
  intro he
  rw [he] at mem
  exact List.not_mem_nil mem

/-- Existence part of the one-tile lemma, including central symmetry.
This statement makes no computability or periodicity assertion. -/
theorem combine : ∃ T : Shape, T ≠ [] ∧ (∀ x : Cell, (1-x.1,1-x.2) ∈ T ↔ x ∈ T) ∧
    (Tiles T ↔ B.Feasible) :=
  ⟨B.plan.tile,B.nonempty_tile,B.plan.central_tile,B.correct⟩

end
end Batch
end QuarterTurns
