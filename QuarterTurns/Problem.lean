import LeanTrominoes.Tiling.Periodic.PeriodicSubspaceTilingCoRE

/-! A lattice monotile, with precisely the four rotations and no reflections.
    A repeated cell in the input list has no effect on a placement. -/

namespace QuarterTurns
open LeanTrominoes.Computability LeanTrominoes.PeriodicSubspaceTiling

abbrev Cell := ℤ × ℤ
abbrev Shape := List Cell
def J (x : Cell) : Cell := (-x.2, x.1)

def turns (k : ℕ) (x : Cell) : Cell :=
  match k with
  | 0 => x
  | 1 => J x
  | 2 => -x
  | _ => -J x

/-- Only indices 0 through 3 are legal. -/
def Covers (s : Shape) (p : ℕ × Cell) (z : Cell) : Prop :=
  p.1 < 4 ∧ ∃ x ∈ s, p.2 + turns p.1 x = z

def Tiles (s : Shape) : Prop :=
  ∃ chosen : Set (ℕ × Cell), ∀ z, ∃! p, p ∈ chosen ∧ Covers s p z

theorem empty : ¬ Tiles [] := by
  rintro ⟨_, h⟩
  obtain ⟨_, ⟨_, _, x, hx, _⟩, _⟩ := h 0
  simp at hx

def encode (s : Shape) : Input Cell :=
  ([0], s.flatMap fun x => [((0,0), x), ((1,0), J x), ((2,0), -x), ((3,0), -J x)])

theorem candidate (s : Shape) (c : ℕ × Cell) :
    c ∈ candidates (encode s) 0 ↔ c.1 < 4 ∧ ∃ x ∈ s, -turns c.1 x = c.2 := by
  rcases c with ⟨k, d⟩
  simp only [candidates, records, encode, List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro ⟨r, ⟨x, hx, hr⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at h <;>
      rcases h with ⟨rfl,rfl⟩ <;> exact ⟨by decide, x, hx, by simp [turns]⟩
  · rintro ⟨hk, x, hx, rfl⟩
    refine ⟨((k,0),turns k x), ⟨x,hx,?_⟩, by simp⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [turns]

private def shift (z : Cell) (p : ℕ × Cell) : ℕ × Cell := (p.1, z+p.2)

private theorem shift_cancel (z : Cell) (p : ℕ × Cell) : shift (-z) (shift z p) = p := by
  simp [shift]

private theorem candidate_iff (s : Shape) (z : Cell) (p : ℕ × Cell) :
    p ∈ candidates (encode s) 0 ↔ Covers s (shift z p) z := by
  rw [candidate]
  simp only [Covers, shift, add_assoc, add_eq_left, neg_eq_iff_add_eq_zero,
    add_comm p.2]

theorem tiles_iff (s : Shape) : Tiles s ↔ Tileable (encode s) := by
  classical
  constructor
  · rintro ⟨chosen,h⟩
    refine ⟨fun k d => decide ((k,d) ∈ chosen), ?_, ?_⟩
    · intro r hr _ _
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [encode]
    rintro q hq z
    have : q = 0 := by simpa [encode] using hq
    subst q
    obtain ⟨p,⟨hp,hc⟩,hu⟩ := h z
    simp only [decide_eq_true_eq, candidate_iff s z]
    refine ⟨shift (-z) p, ?_, ?_⟩
    · change Covers s (shift z (shift (-z) p)) z ∧ shift z (shift (-z) p) ∈ chosen
      simpa [shift] using And.intro hc hp
    · rintro r ⟨hr,hr'⟩
      rw [← hu (shift z r) ⟨hr',hr⟩, shift_cancel]
  · rintro ⟨selected,_,h⟩
    refine ⟨{p | selected p.1 p.2 = true}, fun z => ?_⟩
    obtain ⟨p,⟨hp,hc⟩,hu⟩ := h 0 (by simp [encode]) z
    refine ⟨shift z p, ⟨hc,(candidate_iff s z p).mp hp⟩, ?_⟩
    rintro r ⟨hr,hr'⟩
    have he : shift z (shift (-z) r) = r := by simp [shift]
    have eq := hu (shift (-z) r) ⟨(candidate_iff s z _).mpr (he.symm ▸ hr'), by
      change selected (shift z (shift (-z) r)).1 (shift z (shift (-z) r)).2 = true
      rw [he]; exact hr⟩
    rw [← eq, he]

theorem encode_primrec : Primrec encode := by
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  have j : Primrec J := Primrec.pair (int_negate_primrec.comp Primrec.snd) Primrec.fst
  exact Primrec.pair (Primrec.const [0]) (Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const (0,0)) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const (1,0)) (j.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const (2,0)) (neg.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.pair (Primrec.const (3,0))
            ((neg.comp j).comp Primrec.snd)) (Primrec.const []))))))

theorem tiles_coRE : LeanWang.CoREPred Tiles := by
  have add : Primrec₂ (fun x y : Cell => x+y) := cell_add_primrec
  have neg : Primrec (fun x : Cell => -x) :=
    Primrec.pair (int_negate_primrec.comp Primrec.fst) (int_negate_primrec.comp Primrec.snd)
  exact (LeanWang.REPred.comp (tileable_coRE add neg) encode_primrec.to_comp).of_eq
    (fun s => not_congr (tiles_iff s).symm)

end QuarterTurns
