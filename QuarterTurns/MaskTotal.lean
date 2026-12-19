import QuarterTurns.MaskNames
import QuarterTurns.MaskCircuit

/-! Every nonzero circuit period has a finite certificate. Compactness
is used only to exclude individual finite backgrounds with no bar
partition. No bar tiling has to be enumerated as a positive witness. -/
namespace QuarterTurns.Mask
open Function Certificate Certificate.PR Layers Lift Numerical Orbit Square Read
noncomputable section
open scoped Classical

theorem gather {X Y : Type} (l : List X) (p : X → Y → Prop)
    (h : ∀ x ∈ l, ∃ y, p x y) :
    ∃ r : List Y, ∀ x ∈ l, ∃ y ∈ r, p x y := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨y,hy⟩ := h x List.mem_cons_self
    obtain ⟨r,hr⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
    refine ⟨y::r,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|e
    · exact ⟨y,List.mem_cons_self,hy⟩
    obtain ⟨u,hu,ok⟩ := hr z e
    exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩

namespace Model
variable {d : Rectangles.Data} (F : Model d) {S : Set F.G} {e : Shape} {r : Bool}

theorem agrees (base : Exact S F.M.offset) (eq : region F.input e r = F.M.π ⁻¹' S)
    {a : F.A} {x : Cell} (ex : F.M.π x = F.M.target a) (z t : Cell) :
    same F.input e r x z t ↔ F.M.record base a z = F.M.record base a t := by
  have mem (y : Cell) (b : F.B) (ey : F.M.offset b = F.M.π y) (u : Cell) :
      atOrigin F.input.2.1 x y u ∈ region F.input e r ↔ b = F.M.record base a u := by
    rw [eq,Set.mem_preimage,atOrigin,map_add,map_sub,ex,← ey,sub_add_eq_add_sub]
    exact F.M.record_iff base a b u
  constructor
  · intro h
    obtain ⟨y,hy,ey⟩ := F.find_offset (F.M.record base a z)
    exact (mem y _ ey.symm t).mp ((h y hy).mp ((mem y _ ey.symm z).mpr rfl))
  · intro h y hy
    obtain ⟨b,ey⟩ := F.offset_of hy
    rw [mem y b ey,mem y b ey,h]

theorem supply : ∃ e ∈ subsets (grid F.input.1), passes F.input.1 F.input.2.2 e ∧
    ∃ masks : List Code, ∀ x ∈ F.targets, ∃ m ∈ masks, supplies d F.input e x m := by
  obtain ⟨S,base,pass,masks⟩ := F.forward
  obtain ⟨e,he,eq⟩ := encode_set F.M F.positive S
  refine ⟨e,he,(F.pass_iff eq).mpr pass,gather F.targets (supplies d F.input e) ?_⟩
  intro x hx
  obtain ⟨a,ex⟩ := F.target_of hx
  obtain ⟨m,ok,h⟩ := masks a
  refine ⟨m,ok,fun z _ t _ g => ?_⟩
  exact (F.agrees (e := e) (r := false) base eq ex.symm z t).mpr (h z t g)

theorem reveal (eq : region F.input e r = F.M.π ⁻¹' S) {g : Goal} {Y : Type} {f : Cell → Y}
    (h : Exposes F.M S f) (fac : ∀ z t, f z = f t → source d g z t) :
    ∃ u, reveals d F.input F.targets e g u := by
  obtain ⟨base,a,b,c,i,j,h⟩ := h
  obtain ⟨x,hx,ex⟩ := F.find_target a
  refine ⟨(r,x,b,c,i,j),hx,fun z _ t _ sameAt => fac _ _ (h z t ?_)⟩
  exact (F.agrees base eq ex _ _).mp sameAt

theorem disclose (eq : region F.input e r = F.M.π ⁻¹' S) (h : Decodes F.M S d) :
    ∃ views : List Look, ∀ g ∈ goals d, ∃ u ∈ views, reveals d F.input F.targets e g u := by
  apply gather
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hs
  · exact F.reveal eq h.1 (fun _ _ he => he)
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hs
  exact F.reveal eq (h.2 ⟨s,mem⟩) (fun _ _ he => he)

def evidence (e : Shape) (u : Shape × List Look) :=
  passes F.input.1 F.input.2.2 e →
    ¬ Patch.Fits F.input.2.1 (cells F.input.1 e) u.1 ∨
    ∀ g ∈ goals d, ∃ v ∈ u.2, reveals d F.input F.targets e g v

theorem explain (e : Shape) : ∃ u, F.evidence e u := by
  by_cases test : passes F.input.1 F.input.2.2 e
  · by_cases part : Partition F.input.2.1 (cells F.input.1 e)
    · obtain ⟨S,eq⟩ := decode_set F.M e
      have bars : Partition F.M.d (F.M.π ⁻¹' S) := by rw [← eq]; exact part
      have read : ∃ views : List Look, ∀ g ∈ goals d,
          ∃ u ∈ views, reveals d F.input F.targets e g u := by
        rcases F.reverse S ((F.pass_iff eq).mp test) bars with orig|turn
        · exact F.disclose (e := e) (r := false) eq orig
        · apply F.disclose (r := true) _ turn
          rw [Rotation.preimage,← eq]
          rfl
      obtain ⟨u,hu⟩ := read
      exact ⟨([],u),fun _ => Or.inr hu⟩
    · rw [Patch.compact] at part
      obtain ⟨l,hl⟩ := not_forall.mp part
      exact ⟨(l,[]),fun _ => Or.inl hl⟩
  · exact ⟨([],[]),fun t => (test t).elim⟩

theorem certificate : ∃ w, Check d w ∧ w.1 = F.input := by
  obtain ⟨e,he,t,m,hm⟩ := F.supply
  obtain ⟨r,hr⟩ := gather (subsets (grid F.input.1)) F.evidence (fun f _ => F.explain f)
  refine ⟨(F.input,F.targets,m,r.flatMap Prod.snd,r.map Prod.fst),
    ⟨F.legal,F.chart,⟨e,he,t,hm⟩,?_⟩,rfl⟩
  intro f hf pass
  obtain ⟨u,hu,ev⟩ := hr f hf
  rcases ev pass with bad|reads
  · exact Or.inl ⟨u.1,List.mem_map.mpr ⟨u,hu,rfl⟩,bad⟩
  right
  intro g hg
  obtain ⟨v,hv,ok⟩ := reads g hg
  exact ⟨v,List.mem_flatMap.mpr ⟨u,hu,hv⟩,ok⟩

end Model

theorem total (N : ℕ) (l : List Shape) [NeZero N] : ∃ w, Check (N,l) w := by
  obtain ⟨F⟩ := Circuit.Layout.Forward.certified N l
  obtain ⟨w,h,_⟩ := F.certificate
  exact ⟨w,h⟩

end
end QuarterTurns.Mask
