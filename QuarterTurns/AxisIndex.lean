import QuarterTurns.CircuitReduction
import QuarterTurns.ComparisonPlanes

/-! Address axis identifiers. For repeated descriptions of the same
rectangle, use its first occurrence. Number each axis independently of
any enumeration of a finite type by classical choice. -/
namespace QuarterTurns.Circuit
open Function Grid Address.Network Parameters

namespace Number
variable {N p q : ℕ} [NeZero N] [NeZero p] [NeZero q] {l : List Shape}

def request : Ask N p → ℕ
  | .inl x => 3*x.val
  | .inr (.inl x) => 3*x.val+1
  | .inr (.inr x) => 3*x.val+2

theorem request_inj : Injective (request (N := N) (p := p)) := by
  rintro (x|(x|x)) (y|(y|y)) h <;> simp only [request] at h <;>
    first | omega | congr 1; first | exact ZMod.val_injective _ (by omega) |
      congr 1; exact ZMod.val_injective _ (by omega)

def index (s : Rows l) := l.idxOf s.val

theorem index_inj : Injective (index (l := l)) := by
  intro x y he
  exact Subtype.ext ((List.idxOf_inj x.property).mp he)

abbrev Tag := ℕ × ℕ × Bool

def tag : Axes N p q l → Tag
  | .inl .x => (0,0,false)
  | .inl .y => (1,0,false)
  | .inl .common => (2,0,false)
  | .inl (.horizontal t) => (3,request t,false)
  | .inl (.vertical t) => (4,request t,false)
  | .inl (.bar t) => (5,index t,false)
  | .inr (.horizontal t,b) => (6,request t,b)
  | .inr (.vertical t,b) => (7,request t,b)
  | .inr (.col t,b) => (8,index t,b)
  | .inr (.row t,b) => (9,index t,b)
  | .inr (.product t,b) => (10,index t,b)

theorem tag_inj : Injective (tag (N := N) (p := p) (q := q) (l := l)) := by
  rintro ((_|_|_|a|a|a)|⟨(_|_|_|_|_),b⟩) ((_|_|_|c|c|c)|⟨(_|_|_|_|_),d⟩) <;>
    simp [tag,request_inj.eq_iff,index_inj.eq_iff]

/-- Ten consecutive indices per address axis, after the two position
blocks. The role index ranges from zero to nine. -/
def start (t : Tag) := 14 + 10 * Encodable.encode t

def number (i : Axes N p q l) (j : Fin 10) := start (tag i) + j.val

omit [NeZero N] [NeZero p] [NeZero q] in
theorem fresh (i : Axes N p q l) (j : Fin 10) : 14 ≤ number i j := by
  unfold number start
  omega

theorem distinct {i t : Axes N p q l} {j k : Fin 10} (h : number i j = number t k) :
    i = t ∧ j = k := by
  unfold number start at h
  exact ⟨tag_inj (Encodable.encode_injective (by omega)),Fin.ext (by omega)⟩

theorem coprime {i t : Axes N p q l} {j k : Fin 10} (h : i ≠ t ∨ j ≠ k) :
    (prime N (number i j)).Coprime (prime N (number t k)) :=
  Parameters.coprime _ (fun e => h.elim (fun f => f (distinct e).1) (fun f => f (distinct e).2))

theorem start_pr : Primrec start :=
  Primrec.nat_add.comp (Primrec.const 14) (Primrec.nat_mul.comp (Primrec.const 10) Primrec.encode)

theorem lookup_comp : Computable (fun z : ℕ × Tag × ℕ => prime z.1 (start z.2.1 + z.2.2)) :=
  prime_comp.comp Computable.fst (Primrec.nat_add.comp
    (start_pr.comp (Certificate.PR.fst Primrec.snd)) (Certificate.PR.snd Primrec.snd)).to_comp

end Number
end QuarterTurns.Circuit
