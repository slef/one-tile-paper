import QuarterTurns.Numerical
import QuarterTurns.Factors

/-! A computable one-tile constructor for square quotients. The compiler
itself only sees the two integers and a list representation of the tests.
The correctness proof works in any presentation of the square quotient. -/
namespace QuarterTurns.Numerical
open Certificate Function Orbit Square Spread Reduction Lift Layers
open LeanTrominoes.Computability
noncomputable section

def code (u : Input) := search.choose (prepare u)

theorem code_good (u : Input) : Good (prepare u) (code u) :=
  search.choose_spec.2 _

theorem code_comp : Computable code :=
  search.choose_spec.1.comp Effective.prepare_pr.to_comp

def compile (u : Input) := triple (emit (code u)) ((code u).1*u.2.1)

theorem finish_comp : Computable (fun p : Code × ℤ => triple (emit p.1) (p.1.1*p.2)) := by
  have shape : Primrec (fun p : Code × ℤ => emit p.1) := emit_pr.comp Primrec.fst
  have size : Primrec (fun p : Code × ℤ => (p.1.1 : ℤ)*p.2) :=
    int_multiply_primrec.comp (PR.cast (PR.fst Primrec.fst)) Primrec.snd
  exact (triple_primrec.comp (shape.pair size)).to_comp

theorem computable : Computable compile := by
  have step : Computable (fun u : Input => (code u,u.2.1)) :=
    code_comp.pair (Computable.fst.comp Computable.snd)
  exact (finish_comp.comp step).of_eq (fun _ => rfl)

variable {m d : ℤ} {L : Deck}

theorem symmetric (nv : NonemptyRows L) (x : Cell) :
    (1-x.1,1-x.2) ∈ compile (m,d,L) ↔ x ∈ compile (m,d,L) :=
  central ((code_good (m,d,L)).symmetry (valid nv)) _ x

theorem nonempty (nv : NonemptyRows L) : compile (m,d,L) ≠ [] := by
  let c := code (m,d,L)
  have hc := code_good (m,d,L)
  let l := (prepare (m,d,L)).1
  have hl : l ∈ rows (prepare (m,d,L)) := List.mem_flatMap.mpr
    ⟨l,by simp [bases,l],by simp [rotations]⟩
  obtain ⟨a,ha⟩ := hc.occurs l hl
  obtain ⟨x,hx⟩ := valid nv l hl
  rw [← ha] at hx
  let z := a.val.1 + (c.1 : ℤ) • x
  have hz : z ∈ emit c := List.mem_flatMap.mpr
    ⟨a.val,site_mem a,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  have mem : z ∈ compile (m,d,L) := List.mem_flatMap.mpr ⟨z,hz,List.mem_cons_self⟩
  intro e
  rw [e] at mem
  exact List.not_mem_nil mem

theorem compiler_iff (hm : 0 < m) (hd : 0 < d) (nv : NonemptyRows L) :
    Tiles (compile (m,d,L)) ↔ Joint m d L :=
  ((code_good (m,d,L)).correct (valid nv) d).trans (unpack hm hd)

theorem entry_mem (nv : NonemptyRows L) : pick L.1 ∈ L.1 := by
  obtain ⟨l,ls⟩ := L
  obtain ⟨x,hx⟩ := nv l (by simp [bases])
  cases l <;> simp [pick] at *

theorem periods {E : Set Cell} (nv : NonemptyRows L)
    (test : ∀ l ∈ bases L, ∀ b ∈ shifts m, ∀ k : Fin 4, Exact E (lifted m d l b k))
    (v : Cell) : m • v ∈ Periods E := by
  have each (b : Cell) (hb : b ∈ shifts m) : b ∈ Periods E := by
    have hl : L.1 ∈ bases L := by simp [bases]
    let t : Members L.1 := ⟨pick L.1,List.mem_toFinset.mpr (entry_mem nv)⟩
    refine changed t b ?_ ?_ (test L.1 hl 0 (by simp [shifts]) 0) (test L.1 hl b hb 0)
    · simp [t,lifted,spin,point]
    · intro s hs
      have ne : s.val ≠ pick L.1 := fun e => hs (Subtype.ext e)
      simp [lifted,spin,point,ne]
  have e : m • v = v.1 • ((m,0) : Cell) + v.2 • ((0,m) : Cell) := by
    simp [Prod.ext_iff,mul_comm]
  rw [e]
  exact (Periods E).add_mem ((Periods E).zsmul_mem (each (m,0) (by simp [shifts])) _)
    ((Periods E).zsmul_mem (each (0,m) (by simp [shifts])) _)

variable {G A B H : Type} [AddCommGroup G] (F : Layer G A B H)

def Feasible (F : Layer G A B H) (L : Deck) (d : ℤ) :=
  ∃ S : Set G, (∀ l ∈ bases L, ∀ k, Exact S (fun x : Members l => spin F.turn k (F.π x.val))) ∧
    Partition d (F.π ⁻¹' S)

theorem projects (l : Shape) {b : Cell} (hb : b ∈ shifts F.m) (k : Fin 4) :
    F.π ∘ lifted F.m d l b k = (fun x : Members l => spin F.turn k (F.π x.val)) := by
  have zero (u : Cell) : F.π ((F.m : ℤ) • u) = 0 := by
    rw [← map_zero F.π]
    exact (F.same _ _).mpr ⟨u,(zero_add _).symm⟩
  have vanish : F.π b = 0 := by
    simp [shifts] at hb
    rcases hb with rfl|rfl|rfl
    · exact map_zero _
    · simpa using zero (1,0)
    · simpa using zero (0,1)
  have project (x : Cell) : F.π (point F.m d l b x) = F.π x := by
    rw [point,scale,add_smul,one_smul,mul_smul,map_add,map_add,map_zsmul,zero,smul_zero,zero_add]
    split <;> simp [vanish]
  funext x
  fin_cases k <;> simp [lifted,spin,F.commutes,project]

theorem extract (nv : NonemptyRows L) (P : Set (Bool × Cell))
    (hP : ∀ l ∈ bases L, ∀ b ∈ shifts F.m, ∀ k : Fin 4,
      Equation d P (lifted F.m d l b k)) :
    ∃ S : Set G, (∀ l ∈ bases L, ∀ k, Exact S (fun x : Members l => spin F.turn k (F.π x.val))) ∧
      Injective (points d P) ∧ Set.range (points d P) = F.π ⁻¹' S := by
  have inj := no_repetition (⟨pick L.1,List.mem_toFinset.mpr (entry_mem nv)⟩ : Members L.1)
    (hP L.1 (by simp [bases]) 0 (by simp [shifts]) 0)
  let E := Set.range (points d P)
  have test (l) (hl : l ∈ bases L) (b) (hb : b ∈ shifts F.m) (k) :
      Exact E (lifted F.m d l b k) := (equation_iff inj _).mp (hP l hl b hb k)
  have ker : F.π.ker ≤ Periods E := by
    intro x hx
    obtain ⟨v,hv⟩ := (F.same x 0).mp ((show F.π x = 0 from hx).trans (map_zero F.π).symm)
    rw [hv,zero_add]
    exact periods nv test v
  have eq := descend F.π E ker
  refine ⟨F.π '' E,fun l hl k => ?_,inj,eq⟩
  have hb : (0 : Cell) ∈ shifts F.m := by simp [shifts]
  rw [← projects (d := d) F l hb k,← lift_iff F.π F.onto,← eq]
  exact test l hl _ hb k

theorem joint_iff (nv : NonemptyRows L) : Joint F.m d L ↔ Feasible F L d := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨S,hS,inj,eq⟩ := extract F nv P hP
    exact ⟨S,hS,P,inj,eq⟩
  · rintro ⟨S,tests,P,inj,eq⟩
    refine ⟨P,fun l hl b hb k => ?_⟩
    rw [equation_iff inj,eq,lift_iff F.π F.onto,projects F l hb k]
    exact tests l hl k

/-- Uniform effectivity for the packing and lifting stage. -/
theorem correct (hm : 0 < F.m) (hd : 0 < d) (nv : NonemptyRows L) :
    Tiles (compile (F.m,d,L)) ↔ Feasible F L d :=
  (compiler_iff (by exact_mod_cast hm) hd nv).trans (joint_iff F nv)

end
end QuarterTurns.Numerical
