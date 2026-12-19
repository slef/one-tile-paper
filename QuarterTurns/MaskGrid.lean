import QuarterTurns.MaskPatchCheck
import QuarterTurns.PeriodTable

/-! Numerical witnesses for subsets of an arbitrary finite square
quotient. Every such subset occurs in the same list search. -/
namespace QuarterTurns.Mask
open Function Certificate Certificate.PR Layers Lift Numerical Orbit

def grid (m : ℕ) : Shape :=
  (List.range m).flatMap fun i => (List.range m).map (residue i)

theorem grid_pr : Primrec grid :=
  Primrec.list_flatMap (range Primrec.id)
    (Primrec.list_map (range Primrec.fst) (residue_pr.comp (snd Primrec.fst) Primrec.snd))

theorem inside {m : ℕ} (hm : 0 < m) (z : Cell) : canon m z ∈ grid m := by
  have pos : 0 < (m : ℤ) := by exact_mod_cast hm
  have get (x : ℤ) : (x % m).toNat ∈ List.range m ∧ ((x % m).toNat : ℤ) = x % m := by
    have := Int.emod_nonneg x pos.ne'
    have := Int.emod_lt_of_pos x pos
    rw [List.mem_range]
    omega
  obtain ⟨i,e⟩ := get z.1
  obtain ⟨j,f⟩ := get z.2
  exact List.mem_flatMap.mpr ⟨_,i,List.mem_map.mpr ⟨_,j,Prod.ext e f⟩⟩

theorem canon_iff (m : ℕ) (x y : Cell) : canon m x = canon m y ↔ Square.Aligned m x y := by
  rw [aligned_iff]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

def cells (m : ℕ) (e : Shape) : Set Cell := {z | canon m z ∈ e}

theorem cell_shift (m : ℕ) (e : Shape) (z v : Cell) :
    z + (m : ℤ) • v ∈ cells m e ↔ z ∈ cells m e := by
  change canon m (z + (m : ℤ) • v) ∈ e ↔ canon m z ∈ e
  rw [Periodic.canon_shift]

variable {G A B H : Type} [AddCommGroup G] (M : Layer G A B H)

theorem encode_set (hm : 0 < M.m) (S : Set G) :
    ∃ e ∈ subsets (grid M.m), cells M.m e = M.π ⁻¹' S := by
  obtain ⟨e,he,eq⟩ := restrict (grid M.m) (fun x => M.π x ∈ S)
  refine ⟨e,he,Set.ext fun x => ?_⟩
  change canon M.m x ∈ e ↔ M.π x ∈ S
  rw [eq,canon_eq, and_iff_right (inside hm x)]

theorem decode_set (e : Shape) : ∃ S : Set G, cells M.m e = M.π ⁻¹' S := by
  refine ⟨M.π '' cells M.m e,Set.ext fun x => ⟨fun h => ⟨x,h,rfl⟩,?_⟩⟩
  rintro ⟨y,hy,eq⟩
  change canon M.m y ∈ e at hy
  rw [(canon_iff _ _ _).mpr ((M.same _ _).mp eq)] at hy
  exact hy

def rotations4 : List (Fin 4) := [0,1,2,3]

def passes (m : ℕ) (deck : Deck) (e : Shape) :=
  ∀ l ∈ bases (clean m deck), ∀ k ∈ rotations4, ∀ z ∈ grid m,
    Exactly l (fun x => z - spin J k x ∈ cells m e) True

theorem commutes (k : Fin 4) (x : Cell) : M.π (spin J k x) = spin M.turn k (M.π x) := by
  fin_cases k <;> simp [spin,M.commutes]

theorem passes_iff (hm : 0 < M.m) {e : Shape} {S : Set G} (eq : cells M.m e = M.π ⁻¹' S)
    (deck : Deck) :
    passes M.m deck e ↔ ∀ l ∈ bases (clean M.m deck), ∀ k,
      Exact S (fun x : Members l => spin M.turn k (M.π x.val)) := by
  have h (z : Cell) (l : Shape) (k : Fin 4) :
      Exactly l (fun x => z - spin J k x ∈ cells M.m e) True ↔
      ∃! x : Members l, M.π z - spin M.turn k (M.π x.val) ∈ S := by
    rw [exactly_iff]
    simp only [eq,Set.mem_preimage,map_sub,commutes]
  constructor
  · intro test l hl k z
    obtain ⟨x,rfl⟩ := M.onto z
    have hk : k ∈ rotations4 := by fin_cases k <;> simp [rotations4]
    have t := (h _ _ _).mp (test l hl k hk _ (inside hm x))
    rw [canon_eq] at t
    exact t
  · exact fun test l hl k _ z _ => (h _ _ _).mpr (test l hl k _)

theorem instance_iff (p : Data) (h : Legal p) :
    Numerical.Problem p ↔ ∃ e ∈ subsets (grid p.1),
      passes p.1 p.2.2 e ∧ Partition p.2.1 (cells p.1 e) := by
  let F := ordinary (0 : Sq p.1)
  rw [Numerical.Problem,and_iff_right h]
  constructor
  · rintro ⟨S,tests,part⟩
    obtain ⟨e,he,eq⟩ := encode_set F h.1 S
    exact ⟨e,he,(passes_iff F h.1 eq _).mpr tests,eq.symm ▸ part⟩
  · rintro ⟨e,_,tests,part⟩
    obtain ⟨S,eq⟩ := decode_set F e
    exact ⟨S,(passes_iff F h.1 eq _).mp tests,eq ▸ part⟩

end QuarterTurns.Mask
