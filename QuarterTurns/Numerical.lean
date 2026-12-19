import QuarterTurns.Emit

/-! A uniform numerical representation of the input to the packing stage.
The two integers are the period of the square quotient and the bar spacing.
Rows list arbitrary lattice representatives, before separation and rotation. -/
namespace QuarterTurns.Numerical
open Certificate Function Orbit Square Spread Reduction Lift
open LeanTrominoes.Computability

abbrev Input := ℤ × ℤ × Deck
abbrev Members (l : Shape) := ↥l.toFinset

def shifts (m : ℤ) : Shape := [0,(m,0),(0,m)]

def NonemptyRows (L : Deck) := ∀ l ∈ bases L, ∃ x, x ∈ l

def pick (l : Shape) : Cell := l.head?.getD 0

def point (m d : ℤ) (l : Shape) (b x : Cell) :=
  scale m d • x + if x = pick l then b else 0

def versions (m d : ℤ) (l : Shape) := (shifts m).map fun b => l.map (point m d l b)

def prepare (u : Input) : Deck :=
  (u.2.2.1.map (point u.1 u.2.1 u.2.2.1 0),
    (bases u.2.2).flatMap (versions u.1 u.2.1))

namespace Effective
open Certificate.PR

theorem pick_pr : Primrec pick :=
  Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)

theorem shift_pr : Primrec shifts :=
  Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp
    (Primrec.id.pair (Primrec.const 0))
    (Primrec.list_cons.comp ((Primrec.const 0).pair Primrec.id) (Primrec.const [])))

theorem scale_pr : Primrec₂ scale :=
  int_add_primrec.comp (int_multiply_primrec.comp
    (int_add_primrec.comp (int_multiply_primrec.comp (Primrec.const 2) Primrec.fst)
      (int_multiply_primrec.comp (Primrec.const 2) Primrec.snd)) Primrec.fst) (Primrec.const 1)

variable {X : Type} [Primcodable X] {m d : X → ℤ} {l : X → Shape} {b : X → Cell}

theorem point_pr (hm : Primrec m) (hd : Primrec d) (hl : Primrec l) (hb : Primrec b) :
    Primrec (fun a => (l a).map (point (m a) (d a) (l a) (b a))) := by
  apply Primrec.list_map hl
  unfold Primrec₂
  exact PR.add.comp (cell_scale_primrec.comp ((scale_pr.comp hm hd).comp Primrec.fst) Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.snd ((pick_pr.comp hl).comp Primrec.fst))
      (hb.comp Primrec.fst) (Primrec.const 0))

theorem versions_pr (hm : Primrec m) (hd : Primrec d) (hl : Primrec l) :
    Primrec (fun a => versions (m a) (d a) (l a)) := by
  apply Primrec.list_map (shift_pr.comp hm)
  exact point_pr (hm.comp Primrec.fst) (hd.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd

theorem prepare_pr : Primrec prepare := by
  refine Primrec.pair (point_pr Primrec.fst (fst Primrec.snd) (fst (snd Primrec.snd))
    (Primrec.const 0)) ?_
  apply Primrec.list_flatMap
    (Primrec.list_cons.comp (fst (snd Primrec.snd)) (snd (snd Primrec.snd)))
  exact versions_pr (fst Primrec.fst) (fst (snd Primrec.fst)) Primrec.snd
end Effective

variable {m d : ℤ} {L : Deck}

def lifted (m d : ℤ) (l : Shape) (b : Cell) (k : Fin 4) (x : Members l) :=
  spin J k (point m d l b x.val)

theorem mem_prepared (s : Shape) : s ∈ bases (prepare (m,d,L)) ↔
    ∃ l ∈ bases L, ∃ b ∈ shifts m, l.map (point m d l b) = s := by
  simp only [prepare,bases,List.mem_cons,List.mem_flatMap,versions,List.mem_map]
  exact ⟨fun h => h.elim (fun e => ⟨_,Or.inl rfl,0,by simp [shifts],e.symm⟩) id,Or.inr⟩

theorem mem_rotated (s : Shape) : s ∈ rows (prepare (m,d,L)) ↔
    ∃ l ∈ bases L, ∃ b ∈ shifts m, ∃ k : Fin 4,
      (l.map (point m d l b)).map (spin J k) = s := by
  simp only [rows,List.mem_flatMap,mem_prepared,mem_rotations]
  constructor
  · rintro ⟨_,⟨l,hl,b,hb,rfl⟩,k,rfl⟩
    exact ⟨l,hl,b,hb,k,rfl⟩
  · rintro ⟨l,hl,b,hb,k,rfl⟩
    exact ⟨_,⟨l,hl,b,hb,rfl⟩,k,rfl⟩

theorem valid (nv : NonemptyRows L) : Nonvoid (prepare (m,d,L)) := by
  intro s hs
  obtain ⟨l,hl,b,_,k,rfl⟩ := (mem_rotated _).mp hs
  obtain ⟨x,hx⟩ := nv l hl
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩⟩

theorem safe (hm : 0 < m) (l : Shape) {b : Cell} (hb : b ∈ shifts m) (k : Fin 4) :
    Safe m d (lifted m d l b k) := by
  apply safe_spin (s := fun x : Members l => point m d l b x.val)
  refine ⟨Subtype.val,Subtype.val_injective,fun x => if x.val = pick l then b else 0,?_,fun _ => rfl⟩
  intro i
  simp [shifts] at hb
  dsimp only
  split
  · rcases hb with rfl|rfl|rfl <;> simp [Near] <;> omega
  · simp [Near]; omega

theorem separated (hm : 0 < m) (hd : 0 < d) (l : Shape) {b : Cell} (hb : b ∈ shifts m)
    (k : Fin 4) :
    Nonempty (Direct d (lifted m d l b k)
      (tab d ((l.map (point m d l b)).map (spin J k)))) := by
  rw [tab_eq (r := lifted m d l b k) (by intro x; simp [lifted,Members])]
  exact realizes (safe hm _ hb _) hm hd

def Joint (m d : ℤ) (L : Deck) : Prop :=
  ∃ A : Set (Bool × Cell), ∀ l ∈ bases L, ∀ b ∈ shifts m, ∀ k : Fin 4,
    Equation d A (lifted m d l b k)

theorem unpack (hm : 0 < m) (hd : 0 < d) :
    Simultaneous (prepare (m,d,L)) d ↔ Joint m d L := by
  classical
  constructor
  · rintro ⟨X,hX⟩
    refine ⟨Occupied X,fun l hl b hb k => ?_⟩
    obtain ⟨D⟩ := separated hm hd l hb k
    exact (table_iff D X).mp (hX _ ((mem_rotated _).mpr ⟨l,hl,b,hb,k,rfl⟩))
  · rintro ⟨A,hA⟩
    let X : Config := fun x => if x ∈ A then 1 else 0
    have occ : Occupied X = A := by ext; simp [Occupied,X]
    refine ⟨X,fun s hs => ?_⟩
    obtain ⟨l,hl,b,hb,k,rfl⟩ := (mem_rotated _).mp hs
    obtain ⟨D⟩ := separated hm hd l hb k
    exact (table_iff D X).mpr (by rw [occ]; exact hA l hl b hb k)

end QuarterTurns.Numerical
