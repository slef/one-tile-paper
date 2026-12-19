import QuarterTurns.Comparison
import QuarterTurns.Routing

/-! Simultaneous implementation of every comparison at every address.
Each axis has its own clock groups and private alphabet. One plane per
address suffices for all choices of their inputs. -/
namespace QuarterTurns.Address.Network
open Read Blocks

structure Alphabet (D : Type) where
  A : Type
  B : Type
  K : Type
  I : Type
  J : Type
  R : Type
  [addA : AddCommGroup A]
  [addB : AddCommGroup B]
  [sizeA : Fintype A]
  [sizeB : Fintype B]
  [sizeK : Fintype K]
  [varA : Nontrivial A]
  [varB : Nontrivial B]
  [hasK : Nonempty K]
  slot : D ≃ Option (R × A)
  blocks : K ≃ Slot I J A B

attribute [instance] Alphabet.addA Alphabet.addB Alphabet.sizeA Alphabet.sizeB
  Alphabet.sizeK Alphabet.varA Alphabet.varB Alphabet.hasK

variable {V W : Type} (G : Network V W)
    {D : Ax V W → Type} [∀ i, Zero (D i)] [∀ i, One (D i)]
    [∀ i, NeZero (1 : D i)] [∀ i, Fintype (D i)]
    (F : ∀ i, Alphabet (D i))

abbrev Tables (F : ∀ i, Alphabet (D i)) :=
  ∀ i, Table (D i) (F i).A (F i).B (F i).K

abbrev Clocks (F : ∀ i, Alphabet (D i)) := ∀ i, (F i).A × (F i).B
abbrev Keys (F : ∀ i, Alphabet (D i)) := ∀ i, (F i).K

def Implements (a : Cell → W → Prop) (T : Cell → Point D → Tables F) :=
  (∀ z x i, (T z x i).Valid) ∧
  (∀ z x y i, Same i x y → T z x i = T z y i) ∧
  (∀ z, G.paths.Permitted D (fun e _ => a z e.1)
    (fun i x => Frame.Active ((T z x i).tag (x i)))) ∧
  ∀ x : Point D, ∃ U, Respects
    (fun z (s : Clocks F) (k : Keys F) i => (T z x i).view (x i) (s i) (k i)) U

noncomputable def tables (a : Cell → W → Prop) (z : Cell) (x : Point D) : Tables F :=
  fun i => G.paths.channel i (F i).slot (F i).blocks (fun e => a z e.1) x

theorem implements {a : Cell → W → Prop} (h : G.Planes a) :
    G.Implements F a (G.tables F a) := by
  refine ⟨fun z x i => G.paths.channel_valid i (F i).slot (F i).blocks _ x,
    fun z x y i hxy => G.paths.channel_same i (F i).slot (F i).blocks _ hxy,?_,?_⟩
  · intro z
    have eq : (fun i x => Frame.Active ((G.tables F a z x i).tag (x i))) =
        G.paths.activate (D := D) (fun e => a z e.1) := by
      funext i x
      exact propext (G.paths.active i (F i).slot (F i).blocks _ x)
    rw [eq]
    exact G.paths.permitted _
  · intro x
    obtain ⟨U,hu,hx⟩ := G.local_plane h x
    refine ⟨U,hu,fun u mem j => ?_⟩
    funext s k i
    exact G.paths.local_view i (F i).slot (F i).blocks (hx u mem j) (s i) (k i)

end QuarterTurns.Address.Network
