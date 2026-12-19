import QuarterTurns.Monitor

/-! Rotating a lifted test changes its window offsets by a common
translation. Reindexing the free outputs absorbs their rotation. -/
namespace QuarterTurns.Monitor
open Function Channel Lift Orbit
variable {G P X Q B T : Type}
    [AddCommGroup G] [AddCommGroup P] [AddCommGroup X] [AddCommGroup Q]
    (w : B → G) (inc : X →+ G) (π : P →+ Q)
    (σ : G ≃+ G) (τ : P ≃+ P) (R : X × Q → X × Q)

structure Compatible : Prop where
  window : ∃ v, ∃ e : Equiv.Perm B, ∀ b, σ (w b) = w (e b) + v
  input : ∀ t, σ (inc t.1) = inc (R t).1
  output : ∀ t p, π p = t.2 ↔ π (τ p) = (R t).2

variable {w inc π σ τ R}
    (h : Compatible w inc π σ τ R)

namespace Compatible
include h

theorem comp {σ' : G ≃+ G} {τ' : P ≃+ P} {R' : X × Q → X × Q}
    (g : Compatible w inc π σ' τ' R') :
    Compatible w inc π (σ.trans σ') (τ.trans τ') (R' ∘ R) := by
  obtain ⟨v,e,he⟩ := h.window
  obtain ⟨u,f,hf⟩ := g.window
  refine ⟨⟨u+σ' v,e.trans f,fun b => ?_⟩,fun t => ?_,fun t p => ?_⟩
  · simp only [AddEquiv.trans_apply,he,map_add,hf,Equiv.trans_apply,add_assoc]
  · simp only [AddEquiv.trans_apply,h.input,g.input,comp_apply]
  · exact (h.output t p).trans (g.output _ _)

theorem power (k : Fin 4) :
    Compatible w inc π (Ordinary.power σ k) (Ordinary.power τ k) (spin R k) := by
  fin_cases k
  · exact ⟨⟨0,Equiv.refl _,fun _ => (add_zero _).symm⟩,fun _ => rfl,fun _ _ => Iff.rfl⟩
  · exact h
  · exact h.comp h
  · exact (h.comp h).comp h

theorem rotated (r : T → X × Q) {E : Set (G × P)}
    (pass : Exact E (spread w inc π (R ∘ r))) :
    Exact E (Prod.map σ τ ∘ spread w inc π r) := by
  obtain ⟨v,e,he⟩ := h.window
  let a : Fiber π r ≃ Fiber π (R ∘ r) :=
    Equiv.subtypeEquiv ((Equiv.refl T).prodCongr τ.toEquiv) (fun u => h.output (r u.1) u.2)
  apply PositionSeed.translate_test (e.prodCongr a) (v,0) _ pass
  rintro ⟨b,⟨⟨t,p⟩,hp⟩⟩
  change (σ (w b + inc (r t).1),τ p) = (w (e b) + inc (R (r t)).1,τ p) + (v,0)
  rw [map_add,he,h.input]
  simp [add_right_comm]

theorem turns (r : T → X × Q) {E : Set (G × P)} (k : Fin 4)
    (pass : Exact E (spread w inc π (spin R k ∘ r))) :
    Exact E (spin (Prod.map σ τ) k ∘ spread w inc π r) := by
  have eq : spin (Prod.map σ τ) k = Prod.map (Ordinary.power σ k) (Ordinary.power τ k) := by
    funext x
    fin_cases k <;> rfl
  rw [eq]
  exact (h.power k).rotated r pass

end Compatible

variable (w inc π)
open scoped Classical

noncomputable def test [Fintype B] [Fintype P] (s : Finset (X × Q)) : Finset (G × P) :=
  Ordinary.imageOf (spread w inc π (fun t : ↥s => t.val))

theorem nonempty [Fintype B] [Nonempty B] [Fintype P] (onto : Surjective π)
    {s : Finset (X × Q)} (hs : s.Nonempty) : (test w inc π s).Nonempty := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨p,hp⟩ := onto t.2
  have : Nonempty (Fiber π (fun t : ↥s => t.val)) := ⟨⟨(⟨t,ht⟩,p),hp⟩⟩
  exact Ordinary.imageOf_nonempty _

theorem inj (split : Injective (fun p : B × X => w p.1 + inc p.2)) (s : Finset (X × Q)) :
    Injective (spread w inc π (fun t : ↥s => t.val)) := by
  rintro ⟨b,⟨⟨t,p⟩,ht⟩⟩ ⟨c,⟨⟨u,q⟩,hu⟩⟩ eq
  obtain ⟨a,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj (split (a₁ := (b,t.val.1)) (a₂ := (c,u.val.1)) a)
  have he : t = u := Subtype.ext (Prod.ext e (ht.symm.trans hu))
  subst u
  rfl

variable {w inc π} {E : Set (G × P)}
    [Fintype B] [Fintype P] (base : Exact E (offsets w 0))

def Pass (w : B → G) (inc : X →+ G) (π : P →+ Q)
    (σ : G ≃+ G) (τ : P ≃+ P) (E : Set (G × P)) (s : Finset (X × Q)) :=
  ∀ k, Exact E (fun t : ↥(test w inc π s) => spin (Prod.map σ τ) k t.val)

include base in
theorem decode (onto : Surjective π) (split : Injective (fun p : B × X => w p.1 + inc p.2))
    {s : Finset (X × Q)} (pass : Pass w inc π σ τ E s) (z : G) :
    Exact (direct (localView inc π (output base) z)) (fun t : ↥s => t.val) := by
  apply (slices inc π _ base onto).mp _ z
  exact Ordinary.of_image (inj w inc π split s) (pass 0)

include base h in
theorem realize (onto : Surjective π) {s : Finset (X × Q)}
    (pass : ∀ z k, Exact (direct (localView inc π (output base) z))
      (fun t : ↥s => spin R k t.val)) : Pass w inc π σ τ E s := by
  intro k
  apply PositionSeed.finite_test E (spread w inc π (fun t : ↥s => t.val)) (spin (Prod.map σ τ) k)
  apply h.turns
  exact (slices inc π _ base onto).mpr (fun z => pass z k)

theorem shift_view (f : X → Q) (r : T → X × Q) (a : X)
    (pass : Exact (direct f) r) : Exact (direct (fun x => f (a+x))) r := by
  rw [direct_iff] at pass ⊢
  intro x
  simp only [← add_sub_assoc]
  exact pass (a+x)

end QuarterTurns.Monitor
