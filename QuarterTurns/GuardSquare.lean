import QuarterTurns.GuardInputs

/-! The two lines of an eigenbasis square span even over the full
prime-square ring. Working before reduction avoids any carry assumption. -/
namespace QuarterTurns.Guard
open Function Channel Lift Layers
variable {G P B A : Type} [AddCommGroup G] [AddCommGroup P] [AddCommGroup A]
    {w : B → G} {σ : G ≃+ G} {τ : P ≃+ P} {E : Set (G × P)}

theorem square_turn {U H : Type} (M : Layer (G × P) U (B × P) H)
    (bg : M.turn = Prod.map σ τ) (x : G) : σ (σ x) = -x := by
  obtain ⟨z,e⟩ := M.onto (x,0)
  have he : M.turn (M.turn (x,0)) = -(x,0) := by
    rw [← e,← M.commutes,← M.commutes,show J (J z) = -z by simp [J,Prod.ext_iff],map_neg]
  rw [bg] at he
  exact congrArg Prod.fst he

variable {m : ℕ} (D : Eigen.Data m) (inc : Sq m →+ G)
    (turn : ∀ p : Sq m, σ (inc p) = inc (D.i*p.1,-D.i*p.2))

def diagonal (turn : ∀ p : Sq m, σ (inc p) = inc (D.i*p.1,-D.i*p.2)) :
    Lines σ (ZMod m) where
  dir b k := if b then inc (D.i*k,-D.i*k) else inc (k,k)
  next b k := if b then -k else k
  turn := by
    intro b k
    cases b <;> simp [turn,D.inverse]
  origin := by
    intro b
    refine ⟨0,?_⟩
    simp [show ((0,0) : Sq m) = 0 by rfl]

theorem span (p : Sq m) : ∃ k l, (k,k) + (D.i*l,-D.i*l) = p := by
  refine ⟨D.half*(p.1+p.2),D.half*(D.i*(p.2-p.1)),?_⟩
  have eq (x) : 2*D.half*x = x := by rw [D.two,one_mul]
  have hi : D.i * (D.half*(D.i*(p.2-p.1))) = D.half * (p.1-p.2) := by
    rw [mul_left_comm,D.inverse,neg_sub]
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,neg_mul,hi]
  constructor
  · exact (show _ = 2*D.half*p.1 by ring).trans (eq _)
  · exact (show _ = 2*D.half*p.2 by ring).trans (eq _)

variable (a : View τ A) (base : Exact E (offsets w 0))

theorem live (change : ∃ x p, a.read (output base (x - inc p)) ≠ a.read (output base x)) :
    ∃ b, Lit a (diagonal D inc turn) base b := by
  by_contra! h
  have fixed (b) := (fixed_iff a (diagonal D inc turn) base b).mpr (h b)
  obtain ⟨x,p,ne⟩ := change
  obtain ⟨k,l,rfl⟩ := span D p
  apply ne
  rw [map_add,← sub_sub]
  exact (fixed true (x - inc (k,k)) l).trans (fixed false x k)

/-- The forward assignment can use any function of the sum of the
two frame coordinates, including its low digit, at fixed private inputs. -/
theorem quiet (sum : ∀ x p, p.1 + p.2 = (0 : ZMod m) →
    a.read (output base (x - inc p)) = a.read (output base x)) :
    Fixed a (diagonal D inc turn) base true := by
  intro x k
  exact sum x (D.i*k,-D.i*k) (by simp)

theorem normalized {U H I : Type} [Nonempty U] [Fintype B]
    {M : Layer (G × P) U (B × P) H} {T : I → Finset (G × P)}
    (off : M.offset = offsets w 0) (bg : M.turn = Prod.map σ τ)
    (stable : M.Stable) (h : M.Tests T E) (bars : Partition M.d (M.π ⁻¹' E))
    (change : ∃ x p, a.read (output (base_of_tests off h) (x - inc p)) ≠
      a.read (output (base_of_tests off h) x)) :
    ∃ (S : Set (G × P)) (pass : M.Tests T S), Partition M.d (M.π ⁻¹' S) ∧
      Lit a (diagonal D inc turn) (base_of_tests off pass) false :=
  orient a _ off bg stable (fun k => ⟨k,rfl⟩) h bars (live D inc turn a _ change)

end QuarterTurns.Guard
