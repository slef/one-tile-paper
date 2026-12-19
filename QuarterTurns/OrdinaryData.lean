import QuarterTurns.JointExclusion

/-! Prime clocks, private coordinates and their eigenbasis actions
for one ordinary variable with alphabet J. -/
namespace QuarterTurns.Ordinary
open Blocks RotatedClock Parameters PositionSeed
variable {J : Type}

structure Data (J : Type) where
  p : ℕ
  q : ℕ
  r : J → ℕ
  [hp : Fact p.Prime]
  [hq : Fact q.Prime]
  [hr : ∀ j, Fact (r j).Prime]
  x : Eigen.Data p
  y : Eigen.Data q
  z : ∀ j, Eigen.Data (r j)
  a : Clock.Multiplier (ZMod p)
  b : Clock.Multiplier (ZMod q)
  m : J → ℕ
  n : J → ℕ
  slots : ∀ j, ZMod (r j) ≃ Slot (Fin (m j)) (Fin (n j)) (ZMod p) (ZMod q)

attribute [instance] Data.hp Data.hq Data.hr

namespace Data
variable (F : Data J)

abbrev Tone := ZMod F.p × ZMod F.q
abbrev Digit (j : J) := ZMod (F.r j)
abbrev Key := ∀ j, F.Digit j
abbrev Port := F.Tone × F.Key

def coord (j : J) : F.Digit j ≃+ F.Digit j :=
  (unit (F.z j)).trans (AddEquiv.neg _)

def keys : F.Key ≃+ F.Key := AddEquiv.piCongrRight F.coord

def tones : F.Tone ≃+ F.Tone := (unit F.x).prodCongr (unit F.y)

def input : F.Port ≃+ F.Port :=
  (F.tones.trans (AddEquiv.neg _)).prodCongr F.keys

def outputTurn : F.Port ≃+ F.Port :=
  F.tones.prodCongr (F.keys.trans (AddEquiv.neg _))

theorem diagonal (t : F.Port × F.Port) :
    turn F.x F.y F.keys t = (F.input t.1,F.outputTurn t.2) := by
  rcases t with ⟨⟨⟨s,t⟩,k⟩,⟨a,b⟩,l⟩
  simp only [turn,one_turn]
  change _ = (((-(-F.x.i*s),-(-F.y.i*t)),F.keys k),(-F.x.i*a,-F.y.i*b),-F.keys l)
  simp

variable [Fintype J] [DecidableEq J]

def response (j : J) (t : F.Port) : F.Port := view F.slots j t.1 t.2

omit [Fintype J] in
theorem label_iff (j l : J) : Symbol.Uses (fun k => (F.response j (0,k)).1) l ↔ l = j :=
  uses F.slots j l

noncomputable def tests := Ordinary.tests F.a F.b F.Key

theorem correct (j : J) :
    Pass F.a F.b F.x F.y F.keys (Channel.direct (F.response j)) :=
  realize F.a F.b F.x F.y F.keys F.slots j

omit [Fintype J] [DecidableEq J] in
theorem supply (N i h : ℕ) (r : J → ℕ) (ne : i ≠ h)
    (hi : ∀ j, i < r j) (hh : ∀ j, h < r j) :
    ∃ F : Data J, F.p = prime N i ∧ F.q = prime N h ∧ ∀ j, F.r j = prime N (r j) := by
  let hp (k) : Fact (prime N k).Prime := ⟨isPrime N k⟩
  obtain ⟨a⟩ := multiplier N i
  obtain ⟨b⟩ := multiplier N h
  choose m n blocks using fun j => privates N (hi j) (hh j) ne
  exact ⟨@Data.mk J (prime N i) (prime N h) (fun j => prime N (r j)) (hp i) (hp h) (fun j => hp (r j))
    (Eigen.prime _ (mod_four N i)) (Eigen.prime _ (mod_four N h))
    (fun j => Eigen.prime _ (mod_four N (r j))) a b m n (fun j => Classical.choice (blocks j)),
    rfl,rfl,fun _ => rfl⟩

end Data
end QuarterTurns.Ordinary
