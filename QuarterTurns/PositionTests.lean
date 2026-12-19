import QuarterTurns.PositionPair

/-! All rotations of the three finite tests on one pair of position seeds. -/
namespace QuarterTurns.PositionSeed
open Function Position Layers Blocks Lift Orbit

variable {G X Y : Type} [AddCommGroup G]

theorem translate_test {S : Set G} {u : X → G} {w : Y → G} (e : Y ≃ X)
    (v : G) (eq : ∀ y, w y = u (e y) + v) (h : Exact S u) : Exact S w := by
  intro z
  refine (e.existsUnique_congr ?_).mpr (h (z-v))
  intro y
  rw [eq,add_comm,← sub_sub]

open scoped Classical in
theorem finite_test [Fintype X] (S : Set G) (u : X → G) (f : G → G)
    (h : Exact S (f ∘ u)) :
    Exact S (fun x : ↥(Finset.univ.image u) => f x.val) := by
  intro z
  obtain ⟨x,hx,unique⟩ := h z
  refine ⟨⟨u x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩,hx,?_⟩
  rintro ⟨y,hy⟩ e
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
  exact Subtype.ext (congrArg u (unique t e))

variable {p r q a b c d : ℕ} [Fact a.Prime] [Fact b.Prime] [Fact c.Prime] [Fact d.Prime]
    [NeZero p] [NeZero r] [NeZero q]

def indices (k : Fin 4) (x : Sq p) : Sq p :=
  match k.val with
  | 0 => x
  | 1 => (-1-x.2,x.1)
  | 2 => (-1-x.1,-1-x.2)
  | _ => (x.2,-1-x.1)

def origin (p : ℕ) (k : Fin 4) : Sq (p*p) :=
  let v := -lift (-1 : Digit p)
  match k.val with
  | 0 => 0
  | 1 => (v,0)
  | 2 => (v,v)
  | _ => (0,v)

theorem index_bij (k : Fin 4) : Bijective (indices (p := p) k) := by
  apply Injective.bijective_of_finite
  rintro ⟨i,j⟩ ⟨x,y⟩ h
  fin_cases k <;> simpa [indices,and_comm] using h

theorem window_turn (k : Fin 4) (x : Sq p) :
    spin rot k (Prod.map lift lift x) =
      Prod.map lift lift (indices k x) + origin p k := by
  fin_cases k <;> simp [spin,indices,origin,rot,Prod.map_apply,reversed x.1,reversed x.2]
  simpa using congrArg Neg.neg (reversed x.2).symm

namespace PairData
variable (F : PairData p r q a b c d) (E : Recipe p (ZMod a) (ZMod c))

abbrev Domain (p r q a b c d : ℕ) :=
  Sq p × Inputs r (ZMod a) (ZMod b) × Inputs q (ZMod c) (ZMod d)

def rearrange : Domain p r q a b c d ≃
    Basic p r (ZMod a) (ZMod b) × Inputs q (ZMod c) (ZMod d) where
  toFun := fun ⟨⟨i,j⟩,⟨s,x,y⟩,z⟩ => ((s,i,j,x,y),z)
  invFun := fun ⟨⟨s,i,j,x,y⟩,z⟩ => ((i,j),(s,x,y),z)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def basicOffsets (x : Domain p r q a b c d) :=
  Prod.map base spare (rearrange x)

noncomputable def shuffle (k : Fin 4) : Equiv.Perm (Domain p r q a b c d) :=
  Equiv.prodCongr (Equiv.ofBijective _ (index_bij k)) (Equiv.prodCongr
    (Equiv.ofBijective _ (permute_bij F.A F.B k)) (Equiv.ofBijective _ (permute_bij F.C F.D k)))

def insertWindow (x : Sq (p*p)) (s : Aux r (ZMod a) (ZMod b)) (z : Aux q (ZMod c) (ZMod d)) :
    Space p r (ZMod a) (ZMod b) × Aux q (ZMod c) (ZMod d) :=
  ((s.1,x,s.2),z)

theorem basic_turns (k : Fin 4) :
    Exact (F.graph E) (fun x => spin F.turn k (basicOffsets x)) := by
  refine translate_test ((F.shuffle k).trans rearrange) ((0,origin p k,0,0),0) ?_
    (F.correct E).1
  rintro ⟨i,s,z⟩
  have eq : spin F.turn k (basicOffsets (i,s,z)) =
      insertWindow (spin rot k (Prod.map lift lift i))
        (spin (turnAux F.A F.B) k (spare s)) (spin (turnAux F.C F.D) k (spare z)) := by
    fin_cases k <;> rfl
  rw [eq,window_turn,spare_turn,spare_turn]
  simp [insertWindow,shuffle,rearrange,base,spare,Prod.map_apply]
  rfl

abbrev Ambient (p r q a b c d : ℕ) :=
  Space p r (ZMod a) (ZMod b) × Aux q (ZMod c) (ZMod d)

open scoped Classical
noncomputable def tests : Fin 3 → Finset (Ambient p r q a b c d)
  | 0 => Finset.univ.image basicOffsets
  | 1 => Finset.univ.image F.firstOffsets
  | _ => Finset.univ.image F.secondOffsets

theorem nonempty (i : Fin 3) : (F.tests i).Nonempty := by
  fin_cases i <;> exact Finset.univ_nonempty.image _

theorem tests_exact (i : Fin 3) (k : Fin 4) :
    Exact (F.graph E) (fun x : ↥(F.tests i) => spin F.turn k x.val) := by
  fin_cases i
  · exact finite_test _ basicOffsets (spin F.turn k) (F.basic_turns E k)
  · exact finite_test _ F.firstOffsets (spin F.turn k) ((F.correct E).2.1 k)
  · exact finite_test _ F.secondOffsets (spin F.turn k) ((F.correct E).2.2.1 k)

end PairData
end QuarterTurns.PositionSeed
