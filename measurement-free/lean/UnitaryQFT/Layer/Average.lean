import UnitaryQFT.Layer.Phases

/-! A single pair of batched phase circuits suffices for all rows, so the approximation error enters twice. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

open Shifts

variable {v : Circuit (Batch.Input (Fin r) s)}

variable {u : Circuit (Word s × B)} {M : Sq (Word s × B)}

def average (v : Circuit (Batch.Input (Fin r) s)) (u : Circuit (Word s × B)) :=
  let mixAll := repeatAt r (right (prepare s) (Word s × B))
  seq mixAll (seq (first v B) (seq (repeatAt r (fromInput s B))
    (seq (repeatAt r (left u (Shift s))) (seq (last v B)
      (seq (repeatAt r (toOutput s B)) (adj mixAll))))))

omit [Fintype B] [DecidableEq B] in
theorem average_size (hv : Size v g) (hu : Size u n) :
    Size (average v u) (8*g+r*(n+172*s+2)) := by
  obtain ⟨hl,hr⟩ := sizes hv B
  obtain ⟨hi,ho⟩ := shifts_size s B
  have hm := repeat_size ((prepare_size s).right (Word s × B)) r
  exact (hm.seq (hl.seq ((repeat_size hi r).seq ((repeat_size (hu.left _) r).seq
    (hr.seq ((repeat_size ho r).seq hm.adj)))))).mono (by ring_nf;exact le_rfl)

theorem average_close (hv : Close v (productLayer s r) d) (hu : Has u M) (hi : IsIso M) :
    Close (average v u) (copies r (coherent (Taylor.sandwich (full s) M))) (2*d) := by
  obtain ⟨hl,hr⟩ := phases hv B
  obtain ⟨hx,hy⟩ := shifts_has s B
  have hm := exact_rows ((prepare_has s).right (Word s × B)) r
  have ha := step (exact_rows hy r) (reverse hm) (outputShift_gates s B).iso
  have hb := step hr ha (diagonal_iso fun _ => norm_turn _)
  have hc := step (exact_rows (hu.left (Shift s)) r) hb (hi.onLeft _)
  have hd := step (exact_rows hx r) hc (inputShift_gates s B).iso
  have he := step hl hd (diagonal_iso fun _ => norm_turn _)
  have hf := step hm he ((mix_gates s).right (Word s × B)).iso
  rw [coherent,sandwich_eq]
  simp only [Matrix.mul_assoc,add_zero,zero_add] at hf ⊢
  rw [two_mul]
  exact hf

end Layer

end UnitaryQFT.Preprocessing.Wired
