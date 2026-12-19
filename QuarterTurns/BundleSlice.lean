import QuarterTurns.BundleAttach
import QuarterTurns.Move

/-! Reading a background window on one fixed slice. The chosen window
index and every old output agree with those of the larger system. -/
namespace QuarterTurns.Bundle
open Function Channel Extension Lift Read
variable {ι W D B : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    (F : ∀ i, Ordinary.Data (J i)) {w : B → W} {S : Set (W × D)}
    {E : Set (Ambient F W D)}

noncomputable def entry (base : Exact S (offsets w 0)) (x : W) :=
  ((record base x).1,output base x)

noncomputable def origin (base : Exact S (offsets w 0)) (x : W) :=
  x - w (record base x).1

theorem project (base : Exact E (offsets (window F w) 0)) (p : Ports F) :
    Exact (slice E p) (offsets w 0) := by
  apply Extension.restrict
  intro z
  apply ((Equiv.prodAssoc B D (Ports F)).existsUnique_congr _).mpr (base z)
  rintro ⟨⟨b,d⟩,v⟩
  simp [offsets,pad,window]

theorem projected (base : Exact E (offsets (window F w) 0)) (p : Ports F) (x : W) :
    entry (project F base p) x =
      ((record base (x,p)).1,(output base (x,p)).1) := by
  let b := (record base (x,p)).1
  let d := output base (x,p)
  have he : ((x,p)-window F w b,d) ∈ E :=
    (Channel.basic base (x,p) b d).mpr ⟨rfl,rfl⟩
  have hh : (x-w b,d.1) ∈ slice E p := ⟨d.2,by simpa [window] using he⟩
  obtain ⟨a,c⟩ := (Channel.basic (project F base p) x b d.1).mp hh
  exact Prod.ext a.symm c.symm

/-- All target windows selecting the very same record share its colour. -/
theorem same_record (base : Exact E (offsets (window F w) 0)) (p : Ports F)
    (x : W) (b : B) :
    output base (origin (project F base p) x + w b,p) = output base (x,p) := by
  let z := (x,p)
  have h := (Channel.basic base z (record base z).1 (output base z)).mpr ⟨rfl,rfl⟩
  symm
  apply ((Channel.basic base _ b _).mp _).2
  have eq : (record (project F base p) x).1 = (record base z).1 :=
    congrArg Prod.fst (projected F base p x)
  simpa [origin,window,eq,z] using h

theorem projected_plane (base : Exact E (offsets (window F w) 0)) (p : Ports F)
    {A : Type} (a : W → A)
    (sep : ∀ x y, output base (x,p) = output base (y,p) → a x = a y)
    (b : B) {pos : Cell → W} {U : Set (Bool × Cell)}
    (tile : Respects (fun z => entry base (pos z,p)) U) :
    Respects (fun z => (entry (project F base p) (pos z),
      a (origin (project F base p) (pos z) + w b))) U := by
  apply tile.factor
  intro x y he
  obtain ⟨ind,out⟩ := Prod.mk.inj he
  rw [projected F base,projected F base]
  exact Prod.ext (Prod.ext ind (congrArg Prod.fst out))
    (sep _ _ ((same_record F base p _ b).trans (out.trans (same_record F base p _ b).symm)))

theorem attached_plane (base : Exact S (offsets w 0)) (p : Ports F)
    {A : Type} (a : W → A) (f : A → Ports F → Ports F)
    {pos : Cell → W} {U : Set (Bool × Cell)}
    (tile : Respects (fun z => (entry base (pos z),a (origin base (pos z)))) U) :
    Respects (fun z => entry (basic F base (f ∘ a)) (pos z,p)) U := by
  have eq (x : W) : entry (basic F base (f ∘ a)) (x,p) =
      ((entry base x).1,(entry base x).2,f (a (origin base x)) p) := by
    let h := basic F base (f ∘ a)
    have mem : ((x,p)-window F w (entry base x).1,
        (entry base x).2,f (a (origin base x)) p) ∈ attach S (f ∘ a) := by
      exact ⟨(Channel.basic base x _ _).mpr ⟨rfl,rfl⟩,by simp [window,entry,origin]⟩
    obtain ⟨e,g⟩ := (Channel.basic h _ _ _).mp mem
    exact Prod.ext e.symm g.symm
  apply tile.factor
  intro x y he
  rw [eq,eq,(Prod.mk.inj he).1,(Prod.mk.inj he).2]

end QuarterTurns.Bundle
