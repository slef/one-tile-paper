import QuarterTurns.Periodic
import QuarterTurns.Window

/-! CRT products for the basic window test T₀. A layer remembers the
full quotient, its coarser coset label at the bar spacing, and how the
target inputs and window offsets enumerate these labels. -/
namespace QuarterTurns.Layers
open Function Square Lift Position

theorem aligned_iff (m : ℤ) (x y : Cell) :
    Aligned m x y ↔ x.1 ≡ y.1 [ZMOD m] ∧ x.2 ≡ y.2 [ZMOD m] := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd,Int.modEq_comm (a := x.2),Int.modEq_iff_dvd]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v.1,by simp⟩,⟨v.2,by simp⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),by simp [Prod.ext_iff]; omega⟩

variable {m n : ℕ}

theorem split (cop : m.Coprime n) (x y : Cell) :
    Aligned ((m*n : ℕ) : ℤ) x y ↔ Aligned m x y ∧ Aligned n x y := by
  have hc : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa
  simp only [aligned_iff,Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul hc]
  tauto

theorem crt (cop : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD (m : ℤ)] ∧ z ≡ y [ZMOD (n : ℤ)] := by
  obtain ⟨a,ha⟩ := (ZMod.chineseRemainder cop).surjective ((x : ZMod m),(y : ZMod n))
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast] at ha
  refine ⟨z,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  exact Prod.mk.inj ha

theorem joint (cop : m.Coprime n) (x y : Cell) : ∃ z, Aligned m z x ∧ Aligned n z y := by
  obtain ⟨a,hax,hay⟩ := crt cop x.1 y.1
  obtain ⟨b,hbx,hby⟩ := crt cop x.2 y.2
  exact ⟨(a,b),(aligned_iff _ _ _).mpr ⟨hax,hbx⟩,(aligned_iff _ _ _).mpr ⟨hay,hby⟩⟩

structure Layer (G A B H : Type) [AddCommGroup G] where
  m : ℕ
  d : ℕ
  pos : 0 < d
  π : Cell →+ G
  onto : Surjective π
  same : ∀ x y, π x = π y ↔ Aligned m x y
  label : G → H
  coset : ∀ x y, label (π x) = label (π y) ↔ Aligned d x y
  target : A → G
  offset : B → G
  transversal : Bijective (fun p : A × B => label (target p.1 - offset p.2))

namespace Layer
variable {G A B H G' A' B' H' : Type} [AddCommGroup G] [AddCommGroup G']
variable (L : Layer G A B H) (R : Layer G' A' B' H')

def prod (cop : L.m.Coprime R.m) (step : L.d.Coprime R.d) :
    Layer (G × G') (A × A') (B × B') (H × H') where
  m := L.m * R.m
  d := L.d * R.d
  pos := Nat.mul_pos L.pos R.pos
  π := L.π.prod R.π
  onto := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := L.onto u
    obtain ⟨y,rfl⟩ := R.onto v
    obtain ⟨z,hx,hy⟩ := joint cop x y
    exact ⟨z,Prod.ext ((L.same _ _).mpr hx) ((R.same _ _).mpr hy)⟩
  same := by
    intro x y
    simp only [AddMonoidHom.prod_apply,Prod.mk.injEq,L.same,R.same,split cop]
  label := Prod.map L.label R.label
  coset := by
    intro x y
    simp only [AddMonoidHom.prod_apply,Prod.map_apply,Prod.mk.injEq,L.coset,R.coset,split step]
  target := Prod.map L.target R.target
  offset := Prod.map L.offset R.offset
  transversal := (L.transversal.prodMap R.transversal).comp
    (Equiv.prodProdProdComm A A' B B').bijective

/-- An invertible change of coordinates can absorb unit scalings and
basis choices. The target and offset stay in the new coordinates. -/
def rebase (e : G ≃+ G) (coarse : ∀ x y, L.label (e x) = L.label (e y) ↔ L.label x = L.label y) :
    Layer G A B H where
  m := L.m
  d := L.d
  pos := L.pos
  π := e.toAddMonoidHom.comp L.π
  onto := e.surjective.comp L.onto
  same := fun x y => (e.injective.eq_iff).trans (L.same x y)
  label := L.label
  coset := fun x y => (coarse _ _).trans (L.coset x y)
  target := L.target
  offset := L.offset
  transversal := L.transversal

noncomputable def origin (a : A) (b : B) : Cell :=
  (L.onto (L.target a - L.offset b)).choose

theorem origin_spec (a : A) (b : B) : L.π (L.origin a b) = L.target a - L.offset b :=
  (L.onto _).choose_spec

theorem origins :
    Bijective (fun p : A × B × Cell => L.origin p.1 p.2.1 + (L.d : ℤ) • p.2.2) := by
  have tag (a : A) (b : B) (x : Cell) :
      L.label (L.π (L.origin a b + (L.d : ℤ) • x)) = L.label (L.target a - L.offset b) :=
    ((L.coset _ _).mpr ⟨x,rfl⟩).trans (congrArg L.label (L.origin_spec a b))
  constructor
  · rintro ⟨a,b,x⟩ ⟨a',b',y⟩ e
    have eq := congrArg (L.label ∘ L.π) e
    simp only [comp_apply,tag] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.transversal.1 (a₁ := (a,b)) (a₂ := (a',b')) eq)
    have h := add_left_cancel e
    have hd : (L.d : ℤ) ≠ 0 := by exact_mod_cast L.pos.ne'
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
    have : x = y := Prod.ext (mul_left_cancel₀ hd h.1) (mul_left_cancel₀ hd h.2)
    rw [this]
  · intro z
    obtain ⟨⟨a,b⟩,e⟩ := L.transversal.2 (L.label (L.π z))
    have tagz : L.label (L.π z) = L.label (L.π (L.origin a b)) := by
      rw [origin_spec]; exact e.symm
    obtain ⟨v,hv⟩ := (L.coset _ _).mp tagz
    exact ⟨(a,b,v),hv.symm⟩

variable {S : Set G} (h : Exact S L.offset)

noncomputable def record (h : Exact S L.offset) (a : A) (x : Cell) : B :=
  (h (L.target a + L.π ((L.d : ℤ) • x))).exists.choose

theorem record_iff (h : Exact S L.offset) (a : A) (b : B) (x : Cell) :
    L.target a + L.π ((L.d : ℤ) • x) - L.offset b ∈ S ↔ b = L.record h a x := by
  let z := L.target a + L.π ((L.d : ℤ) • x)
  have he : z - L.offset (L.record h a x) ∈ S := (h z).exists.choose_spec
  exact ⟨fun hb => (h z).unique hb he,fun e => e.symm ▸ he⟩

noncomputable def chart (h : Exact S L.offset) :
    Read.Chart L.d (L.π ⁻¹' S) (L.record h) :=
  Read.chartOfOrigins L.origin L.origins (by
    intro a b x
    rw [Set.mem_preimage,map_add,origin_spec,sub_add_eq_add_sub,record_iff L h])

theorem bar_iff (h : Exact S L.offset) :
    Partition L.d (L.π ⁻¹' S) ↔ ∀ a, ∃ P, Read.Respects (L.record h a) P :=
  Read.partition_iff (L.chart h)

theorem periodic_read (h : Exact S L.offset) {k : ℤ} (p : Periodic.Bars k L.d (L.π ⁻¹' S))
    (a : A) : ∃ P, Periodic.Repeats k P ∧ Read.Respects (L.record h a) P :=
  Periodic.read (L.chart h) p a

end Layer
end QuarterTurns.Layers
