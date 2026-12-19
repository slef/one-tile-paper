import QuarterTurns.WindowTest
import QuarterTurns.ShiftFamily

/-! A collision criterion for all turns of a window test. The omitted
window digits are restored at a common translated target. -/
namespace QuarterTurns.WindowTest.Slot
open Function Channel Lift Orbit
open scoped Classical
noncomputable section
variable {W B D V Q T : Type} [AddCommGroup W] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup V] [AddCommGroup Q] {w : B → W}

def power (σ : W ≃+ W) (k : Fin 4) :=
  spin (fun e => e.trans σ) k (AddEquiv.refl W)

theorem power_pair (σ : W ≃+ W) (τ : D ≃+ D) (k : Fin 4) :
    spin (Prod.map σ τ) k = ⇑((power σ k).prodCongr (power τ k)) := by
  funext z
  fin_cases k <;> rfl

variable (s : Slot w V) (π : D →+ Q) (r : T → W × Q)
    (E : Set (W × D)) (S : W ≃+ W) (R : D ≃+ D)

def Separates : Prop :=
  ∀ (i j : T) (b c : B) (x y : W) (d e : D),
    s.read b = 0 → s.read c = 0 → (x,d) ∈ E → (y,e) ∈ E →
    x + S (w b + (r i).1) = y + S (w c + (r j).1) →
    (r i).2 + π (R.symm d) = (r j).2 + π (R.symm e) → i = j

theorem hits (base : Exact ((S.prodCongr R) ⁻¹' E) (offsets w 0)) (z : W) (i : T) :
    ∃ b x d, s.read b = 0 ∧ (x,d) ∈ E ∧
      x + S (w b + (r i).1) = S (z - s.move (s.result π r base z i).2) ∧
      (r i).2 + π (R.symm d) = (s.result π r base z i).1 := by
  let u := z - (r i).1
  let a := (record base u).1
  let v := s.read a
  let b := a - s.put v
  have hb : s.read b = 0 := by rw [show b = _ from rfl, map_sub,s.back]; exact sub_self _
  have hw : w a = w b + s.move v := by rw [← s.add b hb v]; simp [b]
  refine ⟨b,S (u - w a),R (output base u),hb,
    (Channel.basic base u a (output base u)).mpr ⟨rfl,rfl⟩,?_,?_⟩
  · change _ = S (z - s.move v)
    rw [← map_add,hw]
    unfold u
    congr 1
    abel
  · rw [R.symm_apply_apply]
    rfl

variable [Fintype V] [Fintype Q] [Fintype T]

theorem exact_of_separates (size : Fintype.card T = Fintype.card (Q × V))
    (base : Exact E ((S.prodCongr R) ∘ offsets w 0)) (sep : s.Separates π r E S R) :
    Exact E ((S.prodCongr R) ∘ s.shift π r) := by
  let A := S.prodCongr R
  have other : Exact (A ⁻¹' E) (offsets w 0) := by
    intro z
    simpa only [Set.mem_preimage,map_sub,comp_apply] using base (A z)
  have ex : Exact (A ⁻¹' E) (s.shift π r) := by
    apply s.realize π r other
    intro z
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size⟩
    intro i j h
    obtain ⟨b,x,d,hb,hx,p,q⟩ := s.hits π r E S R other z i
    obtain ⟨c,y,e,hc,hy,u,v⟩ := s.hits π r E S R other z j
    rw [h] at p q
    exact sep i j b c x y d e hb hc hx hy (p.trans u.symm) (q.trans v.symm)
  intro z
  simpa only [Set.mem_preimage,map_sub,A,AddEquiv.apply_symm_apply,comp_apply]
    using ex (A.symm z)

theorem turns [Fintype B] [Fintype D] (size : Fintype.card T = Fintype.card (Q × V))
    (base : Exact E (offsets w 0)) (stable : ShiftFamily.Stable w S)
    (sep : ∀ k, s.Separates π r E (power S k) (power R k)) (k : Fin 4) :
    Exact E (fun a : ↥(s.test π r) => spin (Prod.map S R) k a.val) := by
  have h := ShiftFamily.turns w S R (fun _ : Unit => 0) stable
    (fun _ => ⟨(),fun _ => map_zero S⟩) (fun _ => base) () k
  rw [power_pair] at h ⊢
  exact PositionSeed.finite_test _ (s.shift π r) _
    (s.exact_of_separates π r E _ _ size h (sep k))

end
end QuarterTurns.WindowTest.Slot
