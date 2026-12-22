import UnitaryQFT.Events.Entry

/-! Averaging over the points gives the scaled weight of the row. The three cases are the ordinary term, the linear correction and the cubic correction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable section
open scoped Classical

theorem three (f : Fin 3 → ℂ) :
    (∏ i, turn i (f i)) = f 0 * (f 1 * conj (f 2)) := by
  simp [Fin.prod_univ_succ,turn]

theorem none_iff (a : Ticket k) (v : Sequence p (size a)) :
    Lottery.attach p a v = none ↔ a = none := by cases a <;> simp [Lottery.attach]

theorem row_avg (x : Grid s t) (u : Label (s+t)) (z : Payload p u) :
    avg (row h b d x (u:=u) z) = adjust h b d (volume x) (Lottery.assemble p u z) := by
  rw [row_prod,three,adjust,shape_assemble]
  rcases u with _|j|u
  · simp [mix,localValue,live,Lottery.assemble,Strips.part,Strips.length,Lottery.extra]
  · simp [mix,localValue,live,Lottery.assemble,Strips.part,Strips.length,Lottery.extra,tickets,
      Lottery.attach,localTerm,Strips.bill,skipped]
    ring
  · have he (v : Payload p (some (Sum.inr u))) :
        (Lottery.attach p u.1 (v 0), Lottery.attach p u.2.1 (v 1),
          Lottery.attach p u.2.2 (v 2)) = emptyRow ↔ u = (none,none,none) := by
      simp only [emptyRow,Prod.mk.injEq,none_iff]
      exact ⟨fun ⟨h0,h1,h2⟩ => Prod.ext h0 (Prod.ext h1 h2),
        fun h => ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩⟩
    simp only [mix,localValue,live,Lottery.assemble,Strips.part,Strips.length,Lottery.extra,he,if_true,
      cubicTerm,Strips.three,map_div₀,map_mul,map_pow,map_ofNat,pow_add]
    by_cases hz : u = (none,none,none)
    · simp [hz]
    · simp only [if_neg hz,tickets,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      ring!

abbrev Boxes (m s t : ℕ) := Fin m → Grid s t

def volumes (x : Boxes m s t) := fun i => volume (x i)

def rows (h b d : ℕ) (x : Boxes m s t) {y : Form m (s+t)}
    (z : Stream y p) (v : MatrixOf y (Grid s t)) :=
  ∏ i, row h b d (x i) (u:=y i) (z i) (v i)

theorem rows_avg (x : Boxes m s t) {y : Form m (s+t)} (z : Stream y p) :
    avg (rows h b d x z) = adjusted h b d (volumes x) (restore z) := by
  unfold rows
  rw [avg_prod (X:=fun i => Points s t (y i)) (fun i => row h b d (x i) (u:=y i) (z i))]
  simp only [row_avg,adjusted,restore,volumes]

end

end Events

end UnitaryQFT.Preprocessing.Wired
