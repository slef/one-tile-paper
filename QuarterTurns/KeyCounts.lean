import QuarterTurns.Neck

/-! The counts in Figure 3. The entrance at (8,0) belongs to the
bottom recess but is excluded from the chamber beyond the gate. -/
namespace QuarterTurns.FourKey

def recess := square.filter (fun p => decide (cut p.1 p.2 = 1))
def chamber := recess.erase (8,0)
def body := square.filter has

theorem mem_body (p : Cell) : p ∈ body ↔ inside p ∧ p ∈ tile := by
  simp [body,mem_square,has_iff]

theorem square_nodup : square.Nodup := by
  have eq : square.toFinset = Finset.Ico (0 : ℤ) 30 ×ˢ Finset.Ico (0 : ℤ) 30 := by
    ext p
    simp [mem_square,inside,and_assoc]
  change (square : Multiset Cell).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change square.toFinset.card = square.length
  rw [eq,Finset.card_product]
  have len : square.length = 900 := by decide +kernel
  simp [len]

set_option maxHeartbeats 2400000 in
theorem counts : recess.toFinset.card = 17 ∧ (8,0) ∈ recess ∧
    chamber.toFinset.card = 16 ∧ body.toFinset.card = 832 := by
  have nr : recess.Nodup := square_nodup.filter _
  have nc : chamber.Nodup := nr.erase _
  have nb : body.Nodup := square_nodup.filter _
  rw [List.toFinset_card_of_nodup nr,List.toFinset_card_of_nodup nc,
    List.toFinset_card_of_nodup nb]
  decide +kernel

end QuarterTurns.FourKey
