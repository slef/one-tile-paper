import QuarterTurns.Square

/-! A finite counting proof of the simultaneous difference-cover lemma.
If every assignment misses some demand, repair two disjoint pairs for
that demand. The two repairs can be located from the resulting assignment.
Recording the four old values is therefore enough to undo the repairs. -/

namespace QuarterTurns.Overwrite
open Function Fintype
variable {X Y B R : Type} {k : ℕ}

theorem matching [Fintype B] (l r : B → X) (hl : Injective l) (hr : Injective r)
    (loops : ∀ i j, l i = r i → l j = r j → i = j)
    (big : 3*k+1 ≤ card B) :
    ∃ s : Finset B, s.card = k ∧ ∀ i ∈ s, ∀ j ∈ s, l i ≠ r j := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,disj⟩ := ih (by omega)
    let L := Finset.univ.filter fun i => l i ∈ s.image r
    let H := Finset.univ.filter fun i => r i ∈ s.image l
    let F := Finset.univ.filter fun i => l i = r i
    have left : L.card ≤ k := by
      rw [← hs]
      exact (Finset.card_le_card_of_injOn l (t := s.image r)
        (fun _ h => (Finset.mem_filter.mp h).2) hl.injOn).trans Finset.card_image_le
    have right : H.card ≤ k := by
      rw [← hs]
      exact (Finset.card_le_card_of_injOn r (t := s.image l)
        (fun _ h => (Finset.mem_filter.mp h).2) hr.injOn).trans Finset.card_image_le
    have fixed : F.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
      loops i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have bound : (s ∪ L ∪ H ∪ F).card < (Finset.univ : Finset B).card := by
      have := Finset.card_union_le s L
      have := Finset.card_union_le (s ∪ L) H
      have := Finset.card_union_le (s ∪ L ∪ H) F
      rw [Finset.card_univ]
      omega
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
    simp only [Finset.mem_union,not_or,L,H,F,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    refine ⟨insert a s,by rw [Finset.card_insert_of_notMem ha.1.1.1,hs],?_⟩
    intro i hi j hj h
    rcases Finset.mem_insert.mp hi with rfl|his <;>
      rcases Finset.mem_insert.mp hj with rfl|hjs
    · exact ha.2 h
    · exact ha.1.1.2 (Finset.mem_image.mpr ⟨j,hjs,h.symm⟩)
    · exact ha.1.2 (Finset.mem_image.mpr ⟨i,his,h⟩)
    · exact disj i his j hjs h

abbrev PairIndex (k : ℕ) := Bool × Fin k × Bool

def Hit (v : PairIndex k → X) (w : PairIndex k → Y) (f : X → Y) :=
  ∃ b i, ∀ a, f (v (b,i,a)) = w (b,i,a)

noncomputable def repair (v : PairIndex k → X) (w : PairIndex k → Y)
    (f : X → Y) (t : Bool → Fin k) : X → Y :=
  extend (fun p : Bool × Bool => v (p.1,t p.1,p.2))
    (fun p => w (p.1,t p.1,p.2)) f

variable {v : PairIndex k → X} {w : PairIndex k → Y} {f : X → Y}

theorem repaired (hv : Injective v) (t : Bool → Fin k) (b a : Bool) :
    repair v w f t (v (b,t b,a)) = w (b,t b,a) := by
  have inj : Injective (fun p : Bool × Bool => v (p.1,t p.1,p.2)) := by
    rintro ⟨b,a⟩ ⟨c,d⟩ h
    obtain ⟨rfl,_,rfl⟩ := by simpa only [Prod.mk.injEq] using hv h
    rfl
  exact inj.extend_apply _ _ (b,a)

theorem untouched (t : Bool → Fin k) (x : X)
    (h : ¬∃ b a, v (b,t b,a) = x) : repair v w f t x = f x :=
  extend_apply' _ _ _ (fun ⟨p,hp⟩ => h ⟨p.1,p.2,hp⟩)

theorem locate (hv : Injective v) (miss : ¬ Hit v w f) (t : Bool → Fin k)
    (b : Bool) (i : Fin k) :
    (∀ a, repair v w f t (v (b,i,a)) = w (b,i,a)) ↔ i = t b := by
  refine ⟨fun h => ?_,fun e a => e.symm ▸ repaired hv t b a⟩
  by_contra hn
  apply miss
  refine ⟨b,i,fun a => ?_⟩
  rw [← h, untouched]
  rintro ⟨c,d,he⟩
  obtain ⟨rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using hv he
  exact hn rfl

theorem simultaneous [Fintype X] [Fintype Y] [Nonempty Y] [Fintype R]
    (loc : R → PairIndex k → X) (val : R → PairIndex k → Y)
    (inj : ∀ d, Injective (loc d)) (big : card R * card Y ^ 4 < k^2) :
    ∃ f : X → Y, ∀ d, Hit (loc d) (val d) f := by
  classical
  by_contra! h
  choose d miss using h
  let code := fun p : (X → Y) × (Bool → Fin k) =>
    (d p.1,repair (loc (d p.1)) (val (d p.1)) p.1 p.2,
      fun a b => p.1 (loc (d p.1) (a,p.2 a,b)))
  have unique : Injective code := by
    rintro ⟨f,t⟩ ⟨g,u⟩ eq
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨hd,he,old⟩ := eq
    have mg := miss g
    rw [← hd] at he old mg
    have ht : t = u := by
      funext b
      apply (locate (inj _) mg u b _).mp
      rw [← he]
      exact fun a => repaired (inj _) _ _ _
    subst u
    suffices f = g by simp [this]
    funext x
    by_cases hx : ∃ b a, loc (d f) (b,t b,a) = x
    · obtain ⟨b,a,rfl⟩ := hx
      exact congrFun (congrFun old b) a
    · rw [← untouched (w := val (d f)) (f := f) t x hx,he,untouched _ _ hx]
  have bound := Fintype.card_le_of_injective code unique
  simp only [card_prod,card_fun,card_bool,card_fin] at bound
  have pos : 0 < card Y ^ card X := pow_pos card_pos _
  apply (not_lt_of_ge bound)
  calc
    _ = card Y ^ card X * (card R * card Y ^ 4) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left big pos

/-- Each demand offers two injective lists of locations with at most
one self-pair. Only the chosen locations for that demand must be disjoint. -/
theorem pairs [Fintype X] [Fintype Y] [Nonempty Y] [Fintype B] [Fintype R]
    (loc : R → B → Bool → X) (val : R → B → Bool → Y)
    (inj : ∀ d a, Injective (fun i => loc d i a))
    (loop : ∀ d i j, loc d i false = loc d i true → loc d j false = loc d j true → i = j)
    (many : 3*(2*k)+1 ≤ card B) (big : card R * card Y ^ 4 < k^2) :
    ∃ f : X → Y, ∀ d, ∃ i, ∀ a, f (loc d i a) = val d i a := by
  classical
  have good (d : R) : ∃ e : (Bool × Fin k) ↪ B,
      ∀ p q, loc d (e p) false ≠ loc d (e q) true := by
    obtain ⟨s,hs,disj⟩ := matching _ _ (inj d false) (inj d true) (loop d) many
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Bool × Fin k) (β := ↥s)
      (by simp [hs])
    exact ⟨e.trans (Embedding.subtype _),fun p q => disj _ (e p).2 _ (e q).2⟩
  choose e sep using good
  let v := fun d (p : PairIndex k) => loc d (e d (p.1,p.2.1)) p.2.2
  let w := fun d (p : PairIndex k) => val d (e d (p.1,p.2.1)) p.2.2
  have hv (d : R) : Injective (v d) := by
    rintro ⟨b,i,a⟩ ⟨c,j,z⟩ h
    change loc d (e d (b,i)) a = loc d (e d (c,j)) z at h
    have ha : a = z := by
      cases a <;> cases z
      · rfl
      · exact False.elim (sep d _ _ h)
      · exact False.elim (sep d _ _ h.symm)
      · rfl
    subst z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((e d).injective (inj d a h))
    rfl
  obtain ⟨f,hf⟩ := simultaneous v w hv big
  refine ⟨f,fun d => ?_⟩
  obtain ⟨b,i,hi⟩ := hf d
  exact ⟨e d (b,i),hi⟩

end QuarterTurns.Overwrite
