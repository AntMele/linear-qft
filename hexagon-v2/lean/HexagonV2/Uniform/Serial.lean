import HexagonV2.Uniform.Generator
import HexagonV2.Construction

/-!
# Successive blocks with the same executable source

Only the integer size and precision enter the two algorithms. Their
proofs do not supply lists as advice. The outer cost bound does not
include the exhaustive search for the short block.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

open UnitaryQFT.Preprocessing.Listing

/-- At width P the source uses P bits after the binary point. -/
def source (P : ℕ) : Source P :=
  let v := plain P P
  ⟨v.aux,v.gates⟩

/-- The scan calls the short-list generator once, then translates and
reuses that list to obtain both outputs. -/
def successive (n m : ℕ) : Listing.Output n :=
  if hn : 0 < n then Listing.build source 1 n m hn else ⟨0,[],[]⟩

/-- Only the work after the short list is available. -/
def outer (n m : ℕ) : ℕ :=
  if hn : 0 < n then Listing.overhead source 1 n m hn else 0

/-- A common guarantee for four executable gate lists. The overhead
is the record and serialization count of the successive-block scan. -/
theorem verified :
    ∃ c T : ℕ, ShortGenerator source 1 (2*c) ∧
      ∀ n m : ℕ, 0 < n →
        (0 < m → outer n m ≤ T*(n*Preprocessing.digits n+m*Preprocessing.digits m)) ∧
        ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
          (plain n m).Guarantee n m c (plainWires n) (qft n) ε ∧
          (controlled n m).Guarantee n m c (controlledWires n) (ctrl (qft n)) ε ∧
          Serial (successive n m) m (Listing.budget 1 (2*c)) ε := by
  obtain ⟨c,hc⟩ := parallel Ports.restores
  have hs : ShortGenerator source 1 (2*c) := by
    intro P k _ hp
    have hu := (hc P P (by omega) _ le_rfl).1
    rw [Source.Spec,mul_right_comm 2 c P,mul_comm (2*P),two_mul]
    refine ⟨hu.work,hu.count,?_⟩
    rw [line_eq]
    exact Near.mono ((operator_error_iff _ _ (by positivity)).mpr hu.accuracy.joint)
      ((div_le_self (by positivity) (by norm_num)).trans
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))))
  obtain ⟨T,hT⟩ := hs.outer (by decide)
  refine ⟨c,T,hs,fun n m hn => ⟨?_,?_⟩⟩
  · intro hm
    rw [outer,dif_pos hn]
    exact hT n hn m hm
  · intro ε he
    obtain ⟨hp,ht⟩ := hc n m hn ε he
    refine ⟨hp,ht,?_⟩
    rw [successive,dif_pos hn]
    exact serial_of_valid (hs.valid (by decide) hn he)

end HexagonV2.Uniform
