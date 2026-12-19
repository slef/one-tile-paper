import QuarterTurns.CircuitSlots

/-! The physical quotient for a circuit. The doubled squares use
physical axes for position-seed private digits and eigenaxes for the
frame and addresses. Other primes provide split input/output pairs. -/
namespace QuarterTurns.Circuit.Layout
open Function Parameters Layers Position
attribute [local instance] Circuit.primeFact
noncomputable section
open scoped Classical

variable (N : ℕ) (l : List Shape)
abbrev P := prime N 2
abbrev Q := prime N 9
abbrev Blocks := Pair N (P N) (Q N) l
abbrev Ports := Single N (P N) (Q N) l
abbrev Size := @big N (P N) (Q N) l
abbrev Mod := @little N (P N) (Q N) l
abbrev Wide := ∀ i : Blocks N l, Sq (Size N l i * Size N l i)
abbrev Low := ∀ i : Blocks N l, Sq (Size N l i)
abbrev D := Background.Digits (Mod N l)
abbrev W := (Core.Points N (P N) (Q N) × Wide N l) × D N l
abbrev A := ((Unit × Unit × Unit) × Low N l) × D N l
abbrev B := Core.Windows (P N) (Q N) × Low N l
abbrev Names := Line N (P N) (Q N) l

def line (i : Names N l) : Eigen.Data (Size N l (.inr i)) :=
  match i with
  | none => Eigen.prime _ (mod_four N _)
  | some a => (axisData a).line

def piece (i : Blocks N l) : Layer (Sq (Size N l i * Size N l i)) (Sq (Size N l i))
    (Sq (Size N l i)) (Sq (Size N l i * Size N l i)) :=
  match i with
  | .inl _ => paired _
  | .inr a => (line N l a).double

theorem piece_stable (i : Blocks N l) : (piece N l i).Stable := by
  cases i
  · exact paired_stable
  · exact double_stable _

theorem piece_size (i : Blocks N l) :
    (piece N l i).m = Size N l i * Size N l i := by cases i <;> rfl

theorem full (i : Blocks N l) : (piece N l i).d = (piece N l i).m := by cases i <;> rfl

variable [NeZero N]
instance portsFinite : Fintype (Ports N l) := instFintypeSum _ _
theorem distinct : Pairwise (fun i j => (piece N l i).m.Coprime (piece N l j).m) := by
  intro i j h
  rw [piece_size,piece_size]
  have c := pairs h
  exact (c.mul_right c).mul_left (c.mul_right c)

def aux := Layer.auxiliaries (piece N l) (distinct N l) (full N l)
def core := Core.layer (Core.standard N (NeZero.pos _))

theorem avoids_core {r : ℕ} (h : r ≠ 2 ∧ r ≠ 9) : (core N).m.Coprime (prime N r) := by
  have a := Parameters.coprime N h.1.symm
  have b := Parameters.coprime N h.2.symm
  exact (Parameters.avoids (NeZero.pos N) r).symm.mul_left
    ((a.mul_left a).mul_left (b.mul_left b))

theorem fresh : (core N).m.Coprime (aux N l).m := by
  apply Nat.Coprime.prod_right
  intro i _
  rw [piece_size]
  have c := avoids_core N (big_free i)
  exact c.mul_right c

def inputs := (core N).join (aux N l) (fresh N l)

theorem clean : (inputs N l).m.Coprime (∏ i, Mod N l i) := by
  apply Nat.Coprime.prod_right
  intro j _
  change ((core N).m * (∏ i, (piece N l i).m)).Coprime _
  apply (avoids_core N (little_free j)).mul_left
  apply Nat.Coprime.prod_left
  intro i _
  rw [piece_size]
  exact (separate i j).mul_left (separate i j)

def basis (i : Ports N l) : Eigen.Data (Mod N l i) := Eigen.prime _ (mod_four N _)

def quotient := Background.extend (Mod N l) (basis N l) singles (inputs N l) (clean N l)

theorem stable : (quotient N l).Stable :=
  Background.stable (Mod N l) (basis N l) singles (inputs N l) (clean N l)
    (Layer.join_stable (core N) (aux N l) (fresh N l)
      (Core.stable (Core.standard N (NeZero.pos _)))
      (Layer.aux_stable _ (distinct N l) (full N l) (piece_stable N l)))


def win (b : B N l) : W N l :=
  ((Core.window N b.1,fun i => (high (b.2 i).2,high (b.2 i).1)),0)

def pos (a : A N l) (z : Cell) : W N l :=
  ((Core.plane N (P N) (Q N) z,fun i => Prod.map lift lift (a.1.2 i)),a.2)

def spin := Background.spin (Mod N l) (basis N l) (inputs N l)
def reply := Background.output (Mod N l) (basis N l)

theorem rotation : (quotient N l).turn = Prod.map (spin N l) (reply N l) :=
  Background.rotation _ _ singles (inputs N l) (clean N l)

theorem off : (quotient N l).offset = Channel.offsets (win N l) 0 := by
  rw [quotient,Background.offsets_eq]
  suffices eq : Background.window (Mod N l) (inputs N l) = win N l by rw [eq]
  funext b
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
  change (piece N l i).offset (b.2 i) = _
  cases i <;> rfl

theorem loc (a : A N l) (z : Cell) :
    let M := quotient N l
    M.target a + M.π ((M.d : ℤ) • z) = (pos N l a z,0) := by
  refine (Background.target (Mod N l) (basis N l) singles (inputs N l)
    (clean N l) a z).trans ?_
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change (inputs N l).target a.1 + (inputs N l).π (((inputs N l).d : ℤ) • z) = _
  rw [inputs,Layer.join_step]
  have zero : (aux N l).π (((aux N l).d : ℤ) • z) = 0 := by
    rw [map_zsmul]
    exact (aux N l).zero_mul _
  rw [zero]
  refine Prod.ext (Core.location (Core.standard N (NeZero.pos _)) a.1.1 z) ?_
  change (aux N l).target a.1.2 + 0 = _
  rw [add_zero]
  funext i
  change (piece N l i).target (a.1.2 i) = _
  cases i <;> rfl

def expand : Core.Points N (P N) (Q N) →+ W N l where
  toFun x := ((x,0),0)
  map_zero' := rfl
  map_add' _ _ := by simp

omit [NeZero N] in
theorem slide {r : ℕ} (f : Coord r →+ Core.Points N (P N) (Q N))
    (h : Guard.Sliding f (Core.window N)) :
    Guard.Sliding ((expand N l).comp f) (win N l) := by
  rintro ⟨b,c⟩ t
  obtain ⟨i,d,eq⟩ := h b t
  exact ⟨i,(d,c),by simp [expand,win,eq]⟩

end
end QuarterTurns.Circuit.Layout
