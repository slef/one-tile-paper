import QuarterTurns.ManySquares

/-! The physical quotient of all ordinary channels, including clocks,
private digits and their matching outputs. -/
namespace QuarterTurns.Bundle
open Function Layers Square
variable {ι : Type} {J : ι → Type} (F : ∀ i, Ordinary.Data (J i))

abbrev Axis (J : ι → Type) := ι ⊕ ι ⊕ (Σ i, J i)

def size : Axis J → ℕ
  | .inl i => (F i).p
  | .inr (.inl i) => (F i).q
  | .inr (.inr ⟨i,j⟩) => (F i).r j

def basis : ∀ a, Eigen.Data (size F a)
  | .inl i => (F i).x
  | .inr (.inl i) => (F i).y
  | .inr (.inr ⟨i,j⟩) => (F i).z j

theorem positive (a : Axis J) : 0 < size F a := by
  rcases a with i|i|⟨i,j⟩
  · exact (F i).hp.out.pos
  · exact (F i).hq.out.pos
  · exact ((F i).hr j).out.pos

abbrev Squares := ∀ a, Sq (size F a)

def pack : Squares F ≃+ Ports F × Ports F where
  toFun x := (fun i => (((x (.inl i)).1,(x (.inr (.inl i))).1),
      fun j => (x (.inr (.inr ⟨i,j⟩))).1),
    fun i => (((x (.inl i)).2,(x (.inr (.inl i))).2),
      fun j => (x (.inr (.inr ⟨i,j⟩))).2))
  invFun x
    | .inl i => ((x.1 i).1.1,(x.2 i).1.1)
    | .inr (.inl i) => ((x.1 i).1.2,(x.2 i).1.2)
    | .inr (.inr ⟨i,j⟩) => ((x.1 i).2 j,(x.2 i).2 j)
  left_inv := by
    intro x; funext a
    rcases a with i|i|⟨i,j⟩ <;> rfl
  right_inv := fun _ => rfl
  map_add' _ _ := rfl

def lattice := (pack F).toAddMonoidHom.comp (coordinates (size F) (basis F))

theorem diagonal (x : Cell) :
    lattice F (J := J) (QuarterTurns.J x) =
      (AddEquiv.piCongrRight (fun i => (F i).input) (lattice F x).1,
       AddEquiv.piCongrRight (fun i => (F i).outputTurn) (lattice F x).2) := by
  have eq (a : Axis J) := (basis F a).diagonal x
  apply (pack F).symm.injective
  change (pack F).symm (pack F (coordinates (size F) (basis F) (QuarterTurns.J x))) = _
  rw [AddEquiv.symm_apply_apply]
  funext a
  change (basis F a).basis (reduce _ (QuarterTurns.J x)) = _
  rw [eq]
  have fix {n : ℕ} (a b : ZMod n) : a*b = -(-a*b) := by simp
  rcases a with i|i|⟨i,j⟩
  · exact Prod.ext (fix _ _) rfl
  · exact Prod.ext (fix _ _) rfl
  · exact Prod.ext (fix _ _) (neg_neg _).symm

variable [Fintype ι] [∀ i, Fintype (J i)]
def modulus := ∏ a, size F a

def Distinct := Pairwise (fun i j => (size F i).Coprime (size F j))

def layer (h : Distinct F) : Layer (Ports F × Ports F) (Ports F) (Ports F) (Ports F × Ports F) where
  m := modulus F
  d := modulus F
  pos := Finset.prod_pos (fun i _ => positive F i)
  π := lattice F
  onto := (pack F).surjective.comp (coordinates_onto _ h _)
  same := fun x y => (pack F).injective.eq_iff.trans (coordinates_same _ h _ x y)
  label := id
  coset := fun x y => (pack F).injective.eq_iff.trans (coordinates_same _ h _ x y)
  target p := (p,0)
  offset q := (0,q)
  transversal := by
    simp only [id,Prod.mk_sub_mk,sub_zero,zero_sub]
    exact ((Equiv.refl _).prodCongr (Equiv.neg _)).bijective

open Parameters

/-- All clock primes precede the private primes. N can include
every modulus that has already been used by the background. -/
theorem supply (N : ℕ) (hN : 0 < N) :
    ∃ F : ∀ i, Ordinary.Data (J i), Distinct F ∧ N.Coprime (modulus F) := by
  let c := Fintype.equivFin (ι ⊕ ι)
  let d := Fintype.equivFin (Σ i, J i)
  let n := Fintype.card (ι ⊕ ι)
  let idx : Axis J → ℕ
    | .inl i => (c (.inl i)).val
    | .inr (.inl i) => (c (.inr i)).val
    | .inr (.inr u) => n + (d u).val
  have ci {i j} (h : (c i).val = (c j).val) : i = j := c.injective (Fin.ext h)
  have di {i j} (h : (d i).val = (d j).val) : i = j := d.injective (Fin.ext h)
  have low (i) : (c i).val < n := (c i).isLt
  have fresh (i u) : (c i).val ≠ n + (d u).val := (lt_of_lt_of_le (low i) (Nat.le_add_right _ _)).ne
  have hi : Injective idx := by
    rintro (i|i|i) (j|j|j) e <;> simp only [idx] at e
    · exact congrArg Sum.inl (Sum.inl.inj (ci e))
    · cases ci e
    · exact (fresh _ _ e).elim
    · cases ci e
    · rw [Sum.inr.inj (ci e)]
    · exact (fresh _ _ e).elim
    · exact (fresh _ _ e.symm).elim
    · exact (fresh _ _ e.symm).elim
    · rw [di (Nat.add_left_cancel e)]
  have one (i) := Ordinary.Data.supply N (c (.inl i)).val (c (.inr i)).val
    (fun j : J i => n + (d ⟨i,j⟩).val)
    (fun e => by cases ci e) (fun _ => (low _).trans_le (Nat.le_add_right _ _))
    (fun _ => (low _).trans_le (Nat.le_add_right _ _))
  choose F left right digit using one
  have e (a) : size F a = prime N (idx a) := by
    rcases a with i|i|⟨i,j⟩
    · exact left i
    · exact right i
    · exact digit i j
  refine ⟨F,fun i j ne => ?_,Nat.Coprime.prod_right (fun i _ => ?_)⟩
  · change (size F i).Coprime (size F j)
    rw [e,e]
    exact Parameters.coprime N (hi.ne ne)
  · rw [e]
    exact (avoids hN _).symm

omit [∀ i, Fintype (J i)] in
theorem cycle [Nonempty ι] : ∃ prev : ι → ι, ∀ i j, ∃ n : ℕ, prev^[n] i = j := by
  let n := Fintype.card ι
  have nz : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : ι ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  let prev := fun i => e.symm (e i + 1)
  have loop (i) (k : ℕ) : e (prev^[k] i) = e i + k := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',show ∀ x, e (prev x) = e x + 1 from
        fun x => e.apply_symm_apply _,ih,Nat.cast_succ,add_assoc]
  refine ⟨prev,fun i j => ⟨(e j - e i).val,e.injective ?_⟩⟩
  rw [loop,ZMod.natCast_zmod_val,add_sub_cancel]

end QuarterTurns.Bundle
