import QuarterTurns.Candidates
import QuarterTurns.Overwrite

/-! Simultaneously choose the labels and representatives. The size
bound is intentionally generous to keep the arithmetic elementary. -/
namespace QuarterTurns.Orbit
open Function Square Fintype
open scoped Classical
variable {n : ℕ} {C : Type} (hn : 0 < n)

abbrev Range (m : ℤ) := ↥(Finset.Icc (-m) m)
abbrev Box (m : ℤ) := Range m × Range m
def vec {m : ℤ} (u : Box m) : Cell := (u.1.val,u.2.val)
abbrev Offset (n : ℕ) := {u : Box (side n) // ¬Aligned (side n) (vec u) 0}
abbrev Seed (C : Type) := C × Box 3

instance [Nonempty C] : Nonempty (Seed C) := by
  let z : Range 3 := ⟨0,by simp⟩
  exact ⟨Classical.arbitrary C,z,z⟩

theorem offset_size (h : 0 < n) : card (Offset n) ≤ (65*n)^2 := by
  refine (card_subtype_le _).trans ?_
  rw [card_prod,card_coe,Int.card_Icc,pow_two]
  exact Nat.mul_self_le_mul_self (by unfold side; omega)

def endpoint (i : Sample n) (u : Box (side n)) (b : Bool) : Cell :=
  start i + if b then vec u else 0

theorem bounded (i : Sample n) (u : Box (side n)) (b : Bool) :
    let x := base (endpoint i u b);
    -3*side n ≤ x.1 ∧ x.1 < 4*side n ∧ -3*side n ≤ x.2 ∧ x.2 < 4*side n := by
  have hx := Finset.mem_Icc.mp u.1.property
  have hy := Finset.mem_Icc.mp u.2.property
  unfold base
  generalize phase _ = k
  unfold side at hx hy
  fin_cases k <;> cases b <;> simp [back,endpoint,D,start,vec,side] <;> omega

def digit {x : ℤ} (lo : -3 * side n ≤ x) (hi : x < 4 * side n) : Range 3 :=
  ⟨x / side n,Finset.mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le (positive hn)).mpr lo,
    by have := (Int.ediv_lt_iff_lt_mul (positive hn)).mpr hi; omega⟩⟩

def target (r : C → C) (c : C) (i : Sample n) (u : Box (side n)) (b : Bool) : Seed C :=
  let h := bounded i u b
  (back r (phase (endpoint i u b)) c,digit hn h.1 h.2.1,digit hn h.2.2.1 h.2.2.2)

variable (r : C → C) (f : Grid n → Seed C)

def label (x : Cell) := spin r (phase x) (f (key hn x)).1
def liftAt (x : Cell) :=
  spin D (phase x) (point (key hn x) + side n • vec (f (key hn x)).2)

theorem succeeds (cyc : Cycle r) (c : C) (i : Sample n) (u : Box (side n)) (b : Bool)
    (h : f (key hn (endpoint i u b)) = target hn r c i u b) :
    label hn r f (endpoint i u b) = c ∧ liftAt hn f (endpoint i u b) = endpoint i u b := by
  unfold label liftAt
  rw [h]
  refine ⟨cancel cyc (phase (endpoint i u b)) c,?_⟩
  let x := endpoint i u b
  change spin D (phase x) (point (index hn (base x)) + side n • quot n (base x)) = x
  rw [decompose]
  exact cancel cycleD _ _

theorem congruent (x : Cell) : Aligned (side n) (liftAt hn f x) x := by
  let z := vec (f (key hn x)).2
  have h : Aligned (side n) (point (key hn x) + side n • z) (base x) := by
    apply (same hn).mp
    rw [(same hn).mpr (show Aligned (side n) (point (key hn x) + side n • z)
      (point (key hn x)) from ⟨z,rfl⟩),reduce]
    rfl
  have e := aligned_spin (phase x) h
  rw [base,cancel cycleD] at e
  exact e

theorem fundamental :
    Bijective (fun p : Grid n × Cell => liftAt hn f (point p.1) + side n • p.2) := by
  have red (a : Grid n) (z : Cell) :
      index hn (liftAt hn f (point a) + side n • z) = a := by
    rw [(same hn).mpr ((show Aligned (side n) _ (liftAt hn f (point a))
      from ⟨z,rfl⟩).trans (congruent hn f (point a))),reduce]
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    change liftAt hn f (point a) + side n • x = liftAt hn f (point b) + side n • y at h
    have e := congrArg (index hn) h
    rw [red,red] at e
    subst b
    have eq := add_left_cancel h
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at eq
    exact Prod.ext rfl (Prod.ext (mul_left_cancel₀ (positive hn).ne' eq.1)
      (mul_left_cancel₀ (positive hn).ne' eq.2))
  · intro x
    have h := (same hn).mp (reduce hn (index hn x))
    obtain ⟨z,hz⟩ := ((congruent hn f _).trans h).symm
    exact ⟨(index hn x,z),hz.symm⟩

theorem representative (x : Cell) :
    liftAt hn f (point (index hn x)) = liftAt hn f x ∧
    label hn r f (point (index hn x)) = label hn r f x := by
  have h := (same hn).mp (reduce hn (index hn x))
  simp only [liftAt,label,key_eq hn h,phase_eq h,and_self]

theorem rotate (cyc : Cycle r) (x : Cell) :
    liftAt hn f (D x) = D (liftAt hn f x) ∧ label hn r f (D x) = r (label hn r f x) := by
  simp only [liftAt,label,key_D,phase_D,step cyc,step cycleD,and_self]

variable [Fintype C] [Nonempty C]

/-- Every label sees all required differences as exact integer vectors. -/
def CoversAll (h : 0 < n) (r : C → C) (f : Grid n → Seed C) : Prop :=
  ∀ c x y, Near (side n) x y → ¬Aligned (side n) x y →
    ∃ b a : Grid n, label h r f (point b) = c ∧ label h r f (point a) = c ∧
      x + liftAt h f (point b) = y + liftAt h f (point a)

theorem assignment {k : ℕ} (cyc : Cycle r) (many : 3*(2*k)+1 ≤ n*n)
    (big : card C * (65*n)^2 * card (Seed C)^4 < k^2) :
    ∃ f : Grid n → Seed C, CoversAll hn r f := by
  let loc := fun (d : C × Offset n) (i : Sample n) (b : Bool) =>
    key hn (endpoint i d.2.val b)
  let val := fun (d : C × Offset n) (i : Sample n) (b : Bool) =>
    target hn r d.1 i d.2.val b
  have inj (d : C × Offset n) (b : Bool) : Injective (fun i => loc d i b) :=
    separate hn (if b then vec d.2.val else 0)
  have loop (d : C × Offset n) (i j : Sample n) :
      loc d i false = loc d i true → loc d j false = loc d j true → i = j := by
    simpa [loc,endpoint] using single_loop hn _ d.2.property i j
  have hcard : card (C × Offset n) * card (Seed C)^4 < k^2 := by
    rw [card_prod]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (offset_size hn))) big
  obtain ⟨g,hg⟩ := Overwrite.pairs loc val inj loop (by simpa [Sample] using many) hcard
  refine ⟨g,fun c x y h near => ?_⟩
  let u : Box (side n) :=
    (⟨x.1-y.1,Finset.mem_Icc.mpr ⟨h.1,h.2.1⟩⟩,⟨x.2-y.2,Finset.mem_Icc.mpr h.2.2⟩)
  have hu : ¬Aligned (side n) (vec u) 0 := by
    rintro ⟨a,ha⟩
    change x-y = 0 + side n • a at ha
    rw [zero_add] at ha
    exact near ⟨a,(sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)⟩
  obtain ⟨i,hi⟩ := hg (c,⟨u,hu⟩)
  have result (b : Bool) :
      label hn r g (point (index hn (endpoint i u b))) = c ∧
      liftAt hn g (point (index hn (endpoint i u b))) = endpoint i u b := by
    obtain ⟨e,l⟩ := representative hn r g (endpoint i u b)
    rw [e,l]
    exact succeeds hn r g cyc c i u b (hi b)
  refine ⟨_,_,(result false).1,(result true).1,?_⟩
  rw [(result false).2,(result true).2]
  simp [endpoint,show vec u = x-y by rfl]
  abel

def size (C : Type) [Fintype C] := 8 * (65^2 * card C * card (Seed C)^4 + 1)

theorem size_pos (C : Type) [Fintype C] : 0 < size C := by unfold size; omega

theorem exists_cover (cyc : Cycle r) :
    ∃ f : Grid (size C) → Seed C, CoversAll (size_pos C) r f := by
  let t := 65^2 * card C * card (Seed C)^4 + 1
  have ht : 0 < t := Nat.succ_pos _
  apply assignment _ _ (k := 8*t*t) cyc
  · change 3*(2*(8*t*t))+1 ≤ 8*t*(8*t)
    nlinarith
  · change card C * (65*(8*t))^2 * card (Seed C)^4 < _
    calc
      _ = (8*t)^2 * (65^2 * card C * card (Seed C)^4) := by ring
      _ < (8*t)^2 * t^2 := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        have h : 65^2 * card C * card (Seed C)^4 < t := Nat.lt_succ_self _
        nlinarith
      _ = _ := by ring

omit [Fintype C] [Nonempty C] in
theorem onto (h : CoversAll hn r f) : Surjective (fun a : Grid n => label hn r f (point a)) := by
  intro c
  have hm : 1 < side n := by unfold side; omega
  have bad : ¬Aligned (side n) (1,0) 0 := by
    intro e
    have := Mask.small_eq e (by simp [Near]; omega)
    simp at this
  obtain ⟨b,_,hb,_⟩ := h c (1,0) 0 (by simp [Near]; omega) bad
  exact ⟨b,hb⟩

def mask (h : CoversAll hn r f) (U : C → Table) (both : ∀ c k, ∃ p, (k,p) ∈ U c) :
    Mask (Grid n) where
  m := side n
  pos := positive hn
  W := fun a => liftAt hn f (point a)
  Q := point
  U := fun a => U (label hn r f (point a))
  fundamental := fundamental hn f
  inside := inside
  qinj := point_inj
  diff := by
    intro a x y near bad
    obtain ⟨b,c,hb,hc,e⟩ := h (label hn r f (point a)) x y near bad
    exact ⟨b,c,congrArg U hb,congrArg U hc,e⟩
  both := fun a => both _

end QuarterTurns.Orbit
