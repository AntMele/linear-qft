import UnitaryQFT.Classical.Discard
import UnitaryQFT.Classical.Emit

/-! The two generated bitstreams decode to circuits obeying the bounds
of Theorem I.1. The bit bound here is a bound on output length alone. -/
namespace UnitaryQFT.Preprocessing.Generate
open LinearQFT LinearQFT.Circuit

def plainStream (n m : ℕ) := Binary.write (plain n m)
def controlledStream (n m : ℕ) := Binary.write (controlled n m)

variable {n m : ℕ}

/-- The input to the generator consists of n and m alone. The real ε
enters only the specification. -/
theorem uniform :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      aux n m ≤ C * bits n m ∧
      (plain n m).length ≤ C*(n+m) ∧ (controlled n m).length ≤ C*(n+m) ∧
      Meets (plain n m) (plainWires n) (qft n) ε ∧
      Meets (controlled n m) (controlledWires n) (ctrl (qft n)) ε := by
  obtain ⟨C,h⟩ := bounded
  refine ⟨C,fun n hn m ε he => ?_⟩
  have hb := h n hn m
  obtain ⟨hp,hc,hp',hc'⟩ := correct hn m
  exact ⟨Nat.mul_le_mul_right _ hb, hp.trans (Nat.mul_le_mul_right _ hb),
    hc.trans (Nat.mul_le_mul_right _ hb), hp'.meets (qft_iso n) he,
    hc'.meets (ctrl_iso (qft_iso n)) he⟩

theorem widths :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
      1+n + aux n m ≤ C*(n+m) ∧ (plain n m).length ≤ C*(n+m) ∧
      (controlled n m).length ≤ C*(n+m) := by
  obtain ⟨C,h⟩ := uniform
  refine ⟨2+C,fun n hn m => ?_⟩
  obtain ⟨ha,hp,hc,_⟩ := h n hn m _ le_rfl
  have hh : aux n m ≤ C*(n+m) :=
    ha.trans (Nat.mul_le_mul_left _ ((bit_range hn m).2.trans_eq (add_comm _ _)))
  rw [add_mul]
  omega

theorem streams :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
      Binary.decode _ (plainStream n m) = some (plain n m) ∧
      Binary.decode _ (controlledStream n m) = some (controlled n m) ∧
      (plainStream n m).length + (controlledStream n m).length ≤
        K * (n * digits n + m * digits m) := by
  obtain ⟨C,h⟩ := widths
  let k := C*(2+2*(C+1))*stretch 1 2
  refine ⟨k+k,fun n hn m hm => ?_⟩
  obtain ⟨ha,hp,hc⟩ := h n hn m
  have hb : n + aux n m ≤ C*(n+m) := by omega
  rw [add_mul k]
  exact ⟨Binary.decode_write _, Binary.decode_write _,
    Nat.add_le_add (Binary.combined_output_bound hn hm hb _ hp)
      (Binary.combined_output_bound hn hm ha _ hc)⟩

/-- Count bit transitions from the binary addresses of the two lists.
The bound includes initializing the serializer's clock. -/
theorem serialize :
    ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
      ∃ i j : ℕ, i+j ≤ K*(n*digits n + m*digits m) ∧
        Emit.run i (Emit.boot (plain n m)) = Emit.done (plainStream n m).reverse ∧
        Emit.run j (Emit.boot (controlled n m)) = Emit.done (controlledStream n m).reverse := by
  obtain ⟨C,h⟩ := widths
  let k := C+C*(2+2*(C+1))*stretch 1 2
  refine ⟨k+k,fun n hn m hm => ?_⟩
  obtain ⟨ha,hp,hc⟩ := h n hn m
  have hb : n + aux n m ≤ C*(n+m) := by omega
  obtain ⟨i,hi,hu⟩ := Emit.bound hn hm hb _ hp
  obtain ⟨j,hj,hv⟩ := Emit.bound hn hm ha _ hc
  exact ⟨i,j,by rw [add_mul k]; exact Nat.add_le_add hi hj,hu,hv⟩

theorem arbitrary :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      let m := precision ε
      aux n m ≤ C * bits n m ∧
      (plain n m).length ≤ C*(n+m) ∧ (controlled n m).length ≤ C*(n+m) ∧
      Meets (plain n m) (plainWires n) (qft n) ε ∧
      Meets (controlled n m) (controlledWires n) (ctrl (qft n)) ε := by
  obtain ⟨C,h⟩ := uniform
  exact ⟨C,fun n hn ε he => h n hn _ ε (precision_spec he)⟩

end UnitaryQFT.Preprocessing.Generate
