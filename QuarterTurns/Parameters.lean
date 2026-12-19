import QuarterTurns.Search
import QuarterTurns.Slots
import Mathlib.NumberTheory.PrimesCongruentOne

/-! A computable supply of fresh primes. Each new prime is one modulo
four times the product of those already issued. This deliberately
generous choice works for any ordering respecting the dependencies
between clock primes, line lengths and private digits. -/
namespace QuarterTurns.Parameters
open Certificate
noncomputable section

theorem prime_pr : PrimrecPred Nat.Prime := by
  have div : PrimrecRel (fun m n : ℕ => m ∣ n) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
      (Primrec.const 0)).of_eq (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  apply PrimrecPred.of_eq (p := fun p => 2 ≤ p ∧ ∀ m ∈ List.range p, ¬m ∣ p ∨ m = 1)
  · apply PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.id)
    apply PR.all Primrec.list_range
    exact (PrimrecPred.not div).or (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  · intro p
    simp [Nat.prime_def_lt,imp_iff_not_or]

abbrev State := ℕ × ℕ

/-- State stores a lower bound and the product minus one. -/
def Accept (s : State) (p : ℕ) :=
  p.Prime ∧ s.1+2*(s.2+1) < p ∧ p ≡ 1 [MOD 4*(s.2+1)]

theorem accept_pr : PrimrecRel Accept := by
  have prev : Primrec (fun z : State × ℕ => z.1.2 + 1) :=
    Primrec.nat_add.comp (PR.snd Primrec.fst) (Primrec.const 1)
  have modulus := Primrec.nat_mul.comp (Primrec.const 4) prev
  exact (prime_pr.comp Primrec.snd).and
    ((Primrec.nat_lt.comp (Primrec.nat_add.comp (PR.fst Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) prev)) Primrec.snd).and
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd modulus)
        (Primrec.nat_mod.comp (Primrec.const 1) modulus)))

theorem supply : ∃ f : State → ℕ, Computable f ∧ ∀ s, Accept s (f s) :=
  total_search accept_pr (fun s => Nat.exists_prime_gt_modEq_one _ (by omega))

def fresh := supply.choose

theorem fresh_spec (s : State) : Accept s (fresh s) := supply.choose_spec.2 s

def advance (s : State) : State := (fresh s,(s.2+1)*fresh s-1)

theorem advance_comp : Computable advance := by
  have hf : Computable fresh := supply.choose_spec.1
  have old := (Primrec.nat_add.comp (Primrec.snd (α := ℕ) (β := ℕ)) (Primrec.const 1)).to_comp
  exact hf.pair (Primrec.nat_sub.to_comp.comp
    (Primrec.nat_mul.to_comp.comp old hf) (Computable.const 1))

def state (N i : ℕ) : State := Nat.rec (N+12,0) (fun _ s => advance s) i

def prime (N i : ℕ) := fresh (state N i)

theorem state_comp : Computable₂ state := by
  have initial : Computable (fun z : ℕ × ℕ => (z.1+12,0)) :=
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 12)).pair (Primrec.const 0)).to_comp
  exact Computable.nat_rec (h := fun _ p => advance p.2) Computable.snd initial
    (advance_comp.comp (Computable.snd.comp Computable.snd))

theorem prime_comp : Computable₂ prime := supply.choose_spec.1.comp state_comp

variable {N i j k : ℕ}

theorem spec (N i : ℕ) : Accept (state N i) (prime N i) := fresh_spec _

theorem isPrime (N i : ℕ) : (prime N i).Prime := (spec N i).1

theorem next_bound (N i : ℕ) : (state N (i+1)).1 = prime N i := rfl

theorem next_prod (N i : ℕ) : (state N (i+1)).2+1 = ((state N i).2+1)*prime N i := by
  change ((state N i).2+1)*prime N i-1+1 = _
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (isPrime N i).pos)

theorem increasing (N : ℕ) : StrictMono (prime N) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := (spec N (i+1)).2.1
  rw [next_bound] at h
  omega

theorem large (N i : ℕ) : N + 12 < prime N i := by
  have h := (spec N 0).2.1
  have hi := (increasing N).monotone (Nat.zero_le i)
  change N+12+2*(0+1) < prime N 0 at h
  omega

theorem avoids (hN : 0 < N) (i : ℕ) : (prime N i).Coprime N := by
  apply (isPrime N i).coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd hN h
  have := large N i
  omega

theorem mod_four (N i : ℕ) : prime N i % 4 = 1 :=
  Nat.ModEq.of_dvd (Nat.dvd_mul_right 4 _) (spec N i).2.2

theorem divides (N : ℕ) (h : i < k) : prime N i ∣ (state N k).2+1 := by
  induction k, h using Nat.le_induction with
  | base => rw [next_prod]; exact dvd_mul_left _ _
  | succ k _ ih => rw [next_prod]; exact dvd_mul_of_dvd_left ih _

theorem coprime (N : ℕ) (h : i ≠ j) : (prime N i).Coprime (prime N j) :=
  (Nat.coprime_primes (isPrime N i) (isPrime N j)).mpr ((increasing N).injective.ne h)

theorem pair (N : ℕ) (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    2*(prime N i*prime N j) < prime N k ∧
    prime N k ≡ 1 [MOD 4*(prime N i*prime N j)] := by
  have div := (coprime N ne).mul_dvd_of_dvd_of_dvd (divides N hi) (divides N hj)
  have := Nat.le_of_dvd (Nat.succ_pos _) div
  have h := (spec N k).2.1
  exact ⟨by omega,Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left 4 div) (spec N k).2.2⟩

theorem shared_slots (N : ℕ) (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    ∃ a b c, 0 < a ∧ 0 < b ∧ prime N k =
      a * prime N j + (b * prime N i + c * (prime N i * prime N j)) := by
  obtain ⟨big,res⟩ := pair N hi hj ne
  exact Slots.sizes (coprime N ne.symm) (isPrime N i).one_lt (isPrime N j).one_lt
    big (res.of_dvd (dvd_mul_left _ _))

theorem private_slots (N : ℕ) (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    ∃ a b, prime N k = a * prime N i + b * prime N j := by
  have h := (pair N hi hj ne).1
  exact Slots.partition (coprime N ne.symm) (isPrime N i).one_lt (by omega)

end
end QuarterTurns.Parameters
