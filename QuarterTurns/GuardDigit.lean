import QuarterTurns.ThreeCycle
import QuarterTurns.GuardCompile

/-! The three monitored coordinates are an ordinary frame variable,
one digit of a second ordinary variable, and a background seed. -/
namespace QuarterTurns.Guard
open Function Channel Lift Bundle
variable {W D B K L Q ι : Type} {J : ι → Type} [AddCommGroup W] [AddCommGroup D]
    [AddCommGroup Q] {s : W ≃+ W} {t : D ≃+ D} (r : Lines s K) (u : Lines s L)
    (q : View t Q) (F : ∀ i, Ordinary.Data (J i)) (i j : ι) (tag : J j)
    [DecidableEq ι] [∀ i, DecidableEq (J i)]

def digit (s : W ≃+ W) : Lines (σ F s) ((F j).Digit tag) where
  dir _ k := (0,Pi.single (M := fun a => (F a).Port) j (0,update (0 : (F j).Key) tag k))
  next _ := (F j).coord tag
  turn := by
    intro b k
    refine Prod.ext (map_zero s) ?_
    funext a
    change (F a).input (Pi.single (M := fun i => (F i).Port) j
      (0,update (0 : (F j).Key) tag k) a) = _
    by_cases h : a = j
    · subst a
      simp only [Pi.single_eq_same]
      refine Prod.ext (map_zero ((F j).tones.trans (AddEquiv.neg _))) ?_
      funext m
      change (F j).coord m (update (0 : (F j).Key) tag k m) = _
      by_cases hm : m = tag
      · subst m; simp
      · simp [hm]
    · simp [Pi.single_eq_of_ne h]
  origin := by
    intro b
    refine ⟨0,Prod.ext rfl ?_⟩
    rw [show update (0 : (F j).Key) tag 0 = 0 from update_eq_self _ _]
    exact Pi.single_zero _

def background : View (τ F t) Q where
  read := q.read.comp (AddMonoidHom.fst _ _)
  turn := q.turn
  commute p := q.commute p.1

omit [∀ i, DecidableEq (J i)] in
theorem triple_onto (diff : i ≠ j) (onto : Surjective q.read) :
    Surjective (Three.read (observe F t i) (observe F t j) (background q F)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨p,hp⟩ := onto_pair F i j t diff (a,b)
  obtain ⟨d,rfl⟩ := onto c
  exact ⟨(d,p.2),Prod.ext (Prod.mk.inj hp).1 (Prod.ext (Prod.mk.inj hp).2 rfl)⟩

def policy {X Y : Type} (a : W → X) (d : W → Y) (target : Y) (data : W → Q) :=
  ∀ b x, Constant u a b x ∧ Constant r d b x ∧ Constant u d b x ∧
    Constant r data b x ∧ (¬ Constant r a b x → d x = target → Constant u data b x)

variable {w : B → W} {E : Set (Ambient F W D)}
    (e : Exact E (offsets (window F w) 0))

def Isolated :=
  (∀ b, Fixed (observe F t i) (extend u F) e b) ∧
  (∀ b, Fixed (observe F t j) (extend r F) e b) ∧
  (∀ b, Fixed (observe F t j) (extend u F) e b) ∧
  (∀ b, Fixed (background q F) (extend r F) e b) ∧
  (∀ x p, (background q F).read (output e (x,p)) = (background q F).read (output e (x,0)))

noncomputable def sample (b : Bool) (z : Inputs F W) (l : L) :=
  (background q F).read (output e (z.1 - u.dir b l,0))

theorem location (diff : i ≠ j) {c : W → Colors F} (read : Reads F e c)
    (lock : Isolated r u q F i j e)
    (b : Bool) (z : Inputs F W) (k : K) (x : (F j).Digit tag) (l : L) :
    Three.read (observe F t i) (observe F t j) (background q F)
        (output e (z - Three.offset (extend r F) (digit F j tag s) (extend u F) b k x l)) =
      (signal (observe F t i) (extend r F) e b z k,Rule.varied F j tag c z x,
        sample u q F e b z l) := by
  let m := (extend r F).dir b k
  let n := (digit F j tag s).dir b x
  let o := (extend u F).dir b l
  have move : Three.offset (extend r F) (digit F j tag s) (extend u F) b k x l = m+n+o := rfl
  rw [move,← sub_sub,← sub_sub]
  refine Prod.ext ((lock.1 b (z-m-n) l).trans ?_) (Prod.ext ?_ ?_)
  · change tone F D i (output e (z-m-n)) = tone F D i (output e (z-m))
    rw [read,read]
    simp [n,digit,Pi.single_eq_of_ne diff]
  · have eq := (lock.2.2.1 b (z-m-n) l)
    rw [show z-m-n = z-n-m by abel] at eq
    refine (show tone F D j (output e (z-m-n-o)) = tone F D j (output e (z-n-m)) by
      rw [show z-m-n = z-n-m by abel]; exact eq).trans ((lock.2.1 b (z-n) k).trans ?_)
    change tone F D j (output e (z-n)) = _
    rw [read]
    simp [n,digit,Rule.varied,digit_sub]
  · change (background q F).read (output e (z-m-n-o)) = _
    rw [show z-m-n-o = z-o-n-m by abel]
    refine (lock.2.2.2.1 b (z-o-n) k).trans ?_
    unfold sample
    have eq : (z-o-n).1 = z.1 - u.dir b l := by simp [n,o,digit,extend]
    rw [← eq]
    exact lock.2.2.2.2 (z-o-n).1 (z-o-n).2

end QuarterTurns.Guard
