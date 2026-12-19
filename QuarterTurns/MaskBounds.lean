import QuarterTurns.MaskChart

/-! A common period reduces every mask implication to finitely many
pairs. Equality of integer coordinates is preserved by taking the
same residues on both sides. -/
namespace QuarterTurns.Mask
open Function Certificate Layers Lift Numerical Orbit Square Read

theorem canon_mod {n k : ℕ} (h : n ∣ k) (x : ℤ) :
    x % (k : ℤ) ≡ x [ZMOD n] := by
  apply Int.ModEq.of_dvd (show (n : ℤ) ∣ k by exact_mod_cast h)
  exact Int.emod_emod _ _

theorem pair_mod {n k : ℕ} (h : n ∣ k) (s : Shape) (z : Cell) :
    BarVertex.pair n s (canon k z) = BarVertex.pair n s z := by
  have e (x : ℤ) := (ZMod.intCast_eq_intCast_iff _ _ n).mpr (canon_mod h x)
  simp [BarVertex.pair,canon,e]

theorem word_mod {d : Rectangles.Data} {k : ℕ} (h : d.1 ∣ k) (z : Cell) :
    Rectangles.word d (canon k z) = Rectangles.word d z := by
  funext t
  apply propext
  have eq (x y : ℤ) : x % (k : ℤ) ≡ y [ZMOD d.1] ↔ x ≡ y [ZMOD d.1] :=
    ⟨(canon_mod h x).symm.trans,(canon_mod h x).trans⟩
  simp only [Rectangles.word,Rectangles.bit,canon,eq]

theorem select_mod {c : Centers} {k : ℕ} (p : c.1 ∣ k) (n : c.2.2.1 ∣ k) (x : ℤ) :
    selected c (x % (k : ℤ)) ↔ selected c x := by
  have keep (a b : ℤ) (e : a ≡ b [ZMOD c.1]) (f : a ≡ b [ZMOD c.2.2.1]) :
      center c a ↔ center c b := and_congr
    ⟨e.symm.trans,e.trans⟩ ⟨f.symm.trans,f.trans⟩
  have e := canon_mod p x
  have f := canon_mod n x
  exact or_congr (keep _ _ (e.add_right 1) (f.add_right 1))
    (or_congr (keep _ _ e f) (keep _ _ (e.sub_right 1) (f.sub_right 1)))

theorem stripe_mod {c : Centers} {k : ℕ} (p : c.1 ∣ k) (n : c.2.2.1 ∣ k)
    {z t : Cell} (h : stripe c z t) : stripe c (canon k z) (canon k t) := by
  simp only [stripe,canon,select_mod p n]
  exact ⟨h.1,fun e => congrArg (· % (k : ℤ)) (h.2.1 e),
    fun e => congrArg (· % (k : ℤ)) (h.2.2 e)⟩

def bound (p : Data) (d : Rectangles.Data) (m : Code) :=
  p.1 * d.1 * (m.2.2.2.1 + (if m.2.2.2.1 = 0 then 1 else 0)) *
    (m.2.2.2.2.2.1 + (if m.2.2.2.2.2.1 = 0 then 1 else 0))

theorem enough (p : Data) (d : Rectangles.Data) (m : Code) (hp : Legal p) (hd : 0 < d.1) :
    0 < bound p d m ∧ p.1 ∣ bound p d m ∧ d.1 ∣ bound p d m := by
  have pos (u : ℕ) : 0 < u + (if u = 0 then 1 else 0) := by split <;> omega
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.1 hd) (pos _)) (pos _),
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _⟩

theorem rel_mod {p : Data} {d : Rectangles.Data} {m : Code} (hp : Legal p) (hd : 0 < d.1)
    (ok : valid d m) {z t : Cell} (h : rel d m z t) :
    rel d m (canon (bound p d m) z) (canon (bound p d m) t) := by
  have n := (enough p d m hp hd).2.2
  unfold valid at ok
  simp only [rel] at h ⊢
  split_ifs at ok h ⊢
  · simpa only [common,word_mod n] using h
  · simpa only [row,pair_mod n] using h
  · cases e : m.2.2.1 <;> simp [e,flip,canon] at h ⊢ <;> rw [h]
  · have a : m.2.2.2.1 ≠ 0 := by have := ok.1; omega
    have b := ok.2.ne'
    have g : m.2.2.2.1 ∣ bound p d m := by
      simp only [bound,ite_eq_right a,add_zero]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have f : m.2.2.2.2.2.1 ∣ bound p d m := by simp [bound,b]
    have q := stripe_mod g f h
    cases e : m.2.2.1 <;> simpa [e,flip,canon] using q

theorem same_mod {p : Data} {e : Shape} {r : Bool} (a : Cell) (L : Move)
    {k : ℕ} (hk : p.1 ∣ k) (z t : Cell) :
    same p e r a (L.cell (canon k z)) (L.cell (canon k t)) ↔
      same p e r a (L.cell z) (L.cell t) := by
  have keep (b x : Cell) :
      atOrigin p.2.1 a b (L.cell (canon k x)) ∈ region p e r ↔
      atOrigin p.2.1 a b (L.cell x) ∈ region p e r := by
    obtain ⟨u,hu⟩ := Periodic.divide k x
    obtain ⟨v,hv⟩ := L.shift (canon k x) k u
    rw [← hu] at hv
    rw [hv]
    have ht : atOrigin p.2.1 a b (L.cell (canon k x) + (k : ℤ) • v) =
        atOrigin p.2.1 a b (L.cell (canon k x)) + (k : ℤ) • ((p.2.1 : ℤ) • v) := by
      rw [atOrigin,atOrigin,smul_add,smul_comm (p.2.1 : ℤ),add_assoc]
    obtain ⟨w,hw⟩ := hk
    have h : (k : ℤ) = (p.1 : ℤ) * w := by exact_mod_cast hw
    rw [ht,h,mul_smul]
    cases r
    · exact (cell_shift _ _ _ _).symm
    · change Rotation.lattice _ ∈ cells p.1 e ↔ Rotation.lattice (_ + _) ∈ cells p.1 e
      rw [map_add,map_zsmul,cell_shift]
  simp only [same,keep]

end QuarterTurns.Mask
