import QuarterTurns.MaskBounds

/-! A certificate contains a numerical deck, a transversal, a list of
forward masks, signed readouts and finite obstructions. All quantifiers
in the checker are bounded by explicit lists. -/
namespace QuarterTurns.Mask
open Function Certificate Certificate.PR Layers Lift Numerical Read
abbrev Goal := Bool × Shape
abbrev Look := Bool × Cell × Bool × Bool × ℤ × ℤ
abbrev Proof := Data × Shape × List Code × List Look × List Shape

def move (u : Look) := Move.signed u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

def goals (d : Rectangles.Data) : List Goal := (false,[]) :: d.2.map (true,·)
def source (d : Rectangles.Data) (g : Goal) (z t : Cell) :=
  if g.1 then row d.1 g.2 z t else common d z t

def supplies (d : Rectangles.Data) (p : Data) (e : Shape) (a : Cell) (m : Code) :=
  valid d m ∧ ∀ z ∈ grid (bound p d m), ∀ t ∈ grid (bound p d m),
    rel d m z t → same p e false a z t

def reveals (d : Rectangles.Data) (p : Data) (A e : Shape) (g : Goal) (u : Look) :=
  u.2.1 ∈ A ∧ ∀ z ∈ grid (p.1*d.1), ∀ t ∈ grid (p.1*d.1),
    same p e u.1 u.2.1 ((move u).cell z) ((move u).cell t) → source d g z t

def Check (d : Rectangles.Data) (w : Proof) :=
  let p := w.1
  let A := w.2.1
  Legal p ∧ transversal p.2.1 A (baseRow p) ∧
  (∃ e ∈ subsets (grid p.1), passes p.1 p.2.2 e ∧
    ∀ a ∈ A, ∃ m ∈ w.2.2.1, supplies d p e a m) ∧
  ∀ e ∈ subsets (grid p.1), passes p.1 p.2.2 e →
    (∃ l ∈ w.2.2.2.2, ¬ Patch.Fits p.2.1 (cells p.1 e) l) ∨
    ∀ g ∈ goals d, ∃ u ∈ w.2.2.2.1, reveals d p A e g u

variable {p : Data} {e A : Shape} {d : Rectangles.Data} {g : Goal}
    (hp : Legal p) (ok : passes p.1 p.2.2 e)

theorem supplies.support {a : Cell} {m : Code} (hd : 0 < d.1) (h : supplies d p e a m) :
    Supports d (atPlane p e false hp ok a) := by
  refine ⟨m,h.1,fun z t eq => (same_iff _ _ _ hp ok _ _ _).mp ?_⟩
  have b := enough p d m hp hd
  have localEq := h.2 _ (inside b.1 z) _ (inside b.1 t) (rel_mod hp hd h.1 eq)
  have f (x) : (Move.signed false false 0 0).cell x = x := by simp [Move.signed,Move.line,Move.sign]
  have lift := same_mod (p := p) (e := e) (r := false) a (Move.signed false false 0 0) b.2.1 z t
  simp only [f] at lift
  exact lift.mp localEq

theorem reveals.all {u : Look} (hd : 0 < d.1) (h : reveals d p A e g u) (z t : Cell)
    (eq : atPlane p e u.1 hp ok u.2.1 ((move u).cell z) =
      atPlane p e u.1 hp ok u.2.1 ((move u).cell t)) : source d g z t := by
  have pos := Nat.mul_pos hp.1 hd
  have hx := (same_iff _ _ _ hp ok _ _ _).mpr eq
  have r := h.2 _ (inside pos z) _ (inside pos t)
    ((same_mod _ _ (dvd_mul_right _ _ : p.1 ∣ p.1*d.1) z t).mpr hx)
  have k : d.1 ∣ p.1*d.1 := dvd_mul_left _ _
  simpa only [source,row,common,pair_mod k,word_mod k] using r

theorem reveals.bars {u : Look} {Y : Type} (f : Cell → Y)
    (hd : 0 < d.1) (h : reveals d p A e g u)
    (fac : ∀ z t, source d g z t → f z = f t)
    (chart : transversal p.2.1 A (baseRow p)) (part : Partition p.2.1 (cells p.1 e))
    (ok' : passes p.1 p.2.2 e) (legal : Legal p) : ∃ U, Respects f U := by
  have rotated : Partition p.2.1 (region p e u.1) := by
    cases u.1
    · exact part
    · exact Rotation.partition part
  obtain ⟨U,hu⟩ := (split_iff p e u.1 legal ok' chart).mp rotated _ h.1
  exact ⟨_,(move u).respects hu (fun z t eq => fac _ _ (h.all legal ok' hd z t eq))⟩

theorem sound {N : ℕ} {l : List Shape} {w : Proof} (big : 6 ≤ N) (div : 3 ∣ N)
    (h : Check (N,l) w) : Circuit.Problem (N,l) ↔ Numerical.Problem w.1 := by
  have hd : 0 < (N,l).1 := by change 0 < N; omega
  let _ : NeZero N := ⟨hd.ne'⟩
  let _ : Fact (Parameters.prime N 2).Prime := Circuit.primeFact _ _
  let _ : Fact (Parameters.prime N 9).Prime := Circuit.primeFact _ _
  obtain ⟨legal,chart,⟨e,he,test,planes⟩,back⟩ := h
  rw [instance_iff w.1 legal]
  constructor
  · intro sol
    refine ⟨e,he,test,(split_iff _ _ false legal test chart).mpr ?_⟩
    intro a ha
    obtain ⟨m,_,hm⟩ := planes a ha
    exact (hm.support legal test hd).respects sol
  · rintro ⟨f,hf,pass,part⟩
    rcases back f hf pass with ⟨s,_,bad⟩|reads
    · exact (bad ((Patch.compact _ _).mp part s)).elim
    refine ⟨big,div,(Circuit.characterize (Grid.sizes N 0 7 (NeZero.pos _))).mpr ⟨?_,?_⟩⟩
    · intro t
      obtain ⟨u,_,r⟩ := reads (true,t.val) (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨_,t.property,rfl⟩))
      exact r.bars _ hd (fun _ _ h => h) chart part pass legal
    · obtain ⟨u,_,r⟩ := reads (false,[]) List.mem_cons_self
      exact r.bars _ hd (fun _ _ h => h) chart part pass legal

end QuarterTurns.Mask
