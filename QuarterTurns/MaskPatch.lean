import QuarterTurns.MaskCheck

/-! A bar partition fails exactly when some finite list of target
cells has no consistent choice of centers. Centers outside the list
are allowed and neighboring tests share their decisions. -/
namespace QuarterTurns.Certificate.PR
variable {X Y : Type} [Primcodable X] [Primcodable Y]

def subsets (l : List Y) : List (List Y) :=
  l.foldr (fun y r => r ++ r.map (y :: ·)) [[]]

theorem subsets_pr : Primrec (subsets (Y := Y)) := by
  apply Primrec.list_foldr (h := fun _ p => p.2 ++ p.2.map (p.1 :: ·)) Primrec.id
    (Primrec.const [[]])
  exact Primrec.list_append.comp (snd Primrec.snd) (Primrec.list_map (snd Primrec.snd)
    (Primrec.list_cons.comp (fst (snd Primrec.fst)) Primrec.snd))

omit [Primcodable Y] in
theorem restrict (l : List Y) (p : Y → Prop) :
    ∃ r ∈ subsets l, ∀ x, x ∈ r ↔ x ∈ l ∧ p x := by
  induction l with
  | nil => exact ⟨[],by simp [subsets]⟩
  | cons y l ih =>
    obtain ⟨r,hr,h⟩ := ih
    by_cases hy : p y
    · refine ⟨y::r,List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩),fun x => ?_⟩
      by_cases e : x = y
      · simp [e,hy]
      simp [e,h]
    · refine ⟨r,List.mem_append_left _ hr,fun x => ?_⟩
      by_cases e : x = y
      · simp [e,h,hy]
      simp [e,h]

end QuarterTurns.Certificate.PR

namespace QuarterTurns.Mask.Patch
open Function Certificate.PR Lift

abbrev Pick := Bool × Fin 3
abbrev Center := Bool × Cell
abbrev State := Center → Fin 2

def options : List Pick := [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]
theorem mem (j : Pick) : j ∈ options := by
  rcases j with ⟨_|_,i⟩ <;> fin_cases i <;> simp [options]

def atCell (d : ℤ) (z : Cell) (j : Pick) : Center :=
  (j.1,z - barPoint d (j.1,0) j.2)

theorem at_iff (d : ℤ) (z : Cell) (p : Center) (j : Fin 3) :
    atCell d z (p.1,j) = p ↔ barPoint d p j = z := by
  simp [atCell,barPoint,Prod.ext_iff,sub_eq_iff_eq_add]
  exact and_congr eq_comm eq_comm

def Local (E : Set Cell) (z : Cell) (f : Pick → Prop) :=
  ((∃ j, f j) ↔ z ∈ E) ∧ ∀ i j, f i → f j → i = j

theorem partition_iff (d : ℤ) (E : Set Cell) :
    Partition d E ↔ ∃ q : State, ∀ z, Local E z (fun j => q (atCell d z j) = 1) := by
  classical
  constructor
  · rintro ⟨A,inj,eq⟩
    refine ⟨fun x => if x ∈ A then 1 else 0,fun z => ?_⟩
    simp only [Local,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
    have hit (j : Pick) : barPoint d (atCell d z j) j.2 = z :=
      (at_iff _ _ _ _).mp rfl
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨j,hj⟩
      rw [← eq]
      exact ⟨(⟨_,hj⟩,j.2),hit j⟩
    · intro hz
      rw [← eq] at hz
      obtain ⟨⟨⟨p,hp⟩,j⟩,he⟩ := hz
      exact ⟨(p.1,j),by rw [(at_iff _ _ p j).mpr he]; exact hp⟩
    · intro i j hi hj
      have h := inj (a₁ := (⟨_,hi⟩,i.2)) (a₂ := (⟨_,hj⟩,j.2)) ((hit i).trans (hit j).symm)
      exact congrArg (fun u => (u.1.val.1,u.2)) h
  · rintro ⟨q,h⟩
    let A := {p | q p = 1}
    have hit (p : A) (j) (z) (e : points d A (p,j) = z) :
        q (atCell d z (p.val.1,j)) = 1 := by rw [(at_iff _ _ p.val j).mpr e]; exact p.property
    refine ⟨A,?_,?_⟩
    · rintro ⟨p,i⟩ ⟨b,j⟩ e
      have g := (h _).2 _ _ (hit p i _ e) (hit b j _ rfl)
      have t := congrArg (atCell d (points d A (b,j))) g
      rw [(at_iff _ _ p.val i).mpr e,(at_iff d (points d A (b,j)) b.val j).mpr rfl] at t
      exact Prod.ext (Subtype.ext t) (Prod.mk.inj g).2
    · ext z
      rw [← (h z).1]
      exact ⟨by rintro ⟨⟨p,i⟩,e⟩; exact ⟨_,hit p i _ e⟩,
        by rintro ⟨i,hi⟩; exact ⟨(⟨_,hi⟩,i.2),(at_iff _ _ _ _).mp rfl⟩⟩

def pool (d : ℤ) (l : Shape) : List Center :=
  l.flatMap fun z => options.map (atCell d z)

def Fits (d : ℤ) (E : Set Cell) (l : Shape) :=
  ∃ A ∈ subsets (pool d l), ∀ z ∈ l, Local E z (fun j => atCell d z j ∈ A)

theorem compact (d : ℤ) (E : Set Cell) :
    Partition d E ↔ ∀ l, Fits d E l := by
  classical
  rw [partition_iff]
  constructor
  · rintro ⟨q,h⟩ l
    obtain ⟨r,hr,sub⟩ := restrict (pool d l) (fun p => q p = 1)
    refine ⟨r,hr,fun z hz => ?_⟩
    have eq (j : Pick) : atCell d z j ∈ r ↔ q (atCell d z j) = 1 := by
      rw [sub]
      exact and_iff_right (List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨j,mem j,rfl⟩⟩)
    simpa only [Local,eq] using h z
  · intro test
    let T := fun z => {q : State | Local E z (fun j => q (atCell d z j) = 1)}
    have closed (z) : IsClosed (T z) := by
      let g : State → Pick → Fin 2 := fun q j => q (atCell d z j)
      have con : Continuous g := continuous_pi fun _ => continuous_apply _
      exact (isClosed_discrete {p : Pick → Fin 2 | Local E z (fun j => p j = 1)}).preimage con
    have ne (l : Finset Cell) : (Set.univ ∩ ⋂ z ∈ l, T z).Nonempty := by
      obtain ⟨A,_,ok⟩ := test l.toList
      refine ⟨fun p => if p ∈ A then 1 else 0,Set.mem_univ _,Set.mem_iInter.mpr fun z =>
        Set.mem_iInter.mpr fun hz => ?_⟩
      simpa [T,Local] using ok z (Finset.mem_toList.mpr hz)
    obtain ⟨q,_,h⟩ := isCompact_univ.inter_iInter_nonempty T closed ne
    exact ⟨q,fun z => Set.mem_iInter.mp h z⟩

end QuarterTurns.Mask.Patch
