import UnitaryQFT.Encoding.Groups
import UnitaryQFT.Circuit.Alphabet

/-! A family of physical encoders. The circuit writes all inputs to the
local phase gates by XOR into the output registers. It also works when
the masks are in superposition. The cost excludes preparation of the
masks and the local phase gates themselves. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

/-- All encoder choices precede the quantifiers for the two word widths.
The same circuit description works for arbitrary binary mask inputs. -/
theorem physical_arithmetic :
    ∃ (α η : ℝ) (C d : ℕ), 0 < α ∧ 0 < η ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    ∃ (R K O : Type) (_ : Fintype R) (_ : Fintype K) (_ : Fintype O)
      (_ : DecidableEq R) (_ : DecidableEq K) (_ : DecidableEq O) (_ : Nonempty R)
      (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ) (A : Matrix O (Group R) ℤ),
      Codes α C G H E ∧ Distance η A ∧ Fintype.card O ≤ d * Fintype.card (Group R) ∧
      ∀ s k : ℕ,
        let b := 50000 * (d+1) * C * Fintype.card I * (s+1)
        let U := move (write (selected (s := s) (k := k)
          G H (allGroups A) (repeatRows (repeatNext (cyclic R O))) E))
        Gates 3 U b b ∧ Alphabet U (9*b) b := by
  classical
  obtain ⟨α,C,hα,h⟩ := codes_exist
  obtain ⟨η,d,hη,hh⟩ := linear_encoder
  refine ⟨α,η,C,d,hα,hη,?_⟩
  intro I _ _ _
  obtain ⟨R,K,fr,fk,G,H,E,hc⟩ := h I
  letI : Nonempty R := groups_nonempty hc
  obtain ⟨O,fo,A,hl,ha,hd⟩ := hh (Group R)
  refine ⟨R,K,O,fr,fk,fo,inferInstance,inferInstance,inferInstance,inferInstance,
    G,H,E,A,hc,hd,hl,?_⟩
  intro s k
  have hu := grouped_gates hc ha hl (cyclic R O) s k
  exact ⟨hu, Alphabet.of_gates hu⟩

variable {I J O K : Type} [Fintype I] [Fintype J] [Fintype O] [DecidableEq O] [Fintype K]
  {s j : ℕ}

def productOn (f : Pair s → ℂ) (v : Input I s) := ∏ i, f (v.1 i,v.2 i)

def localProduct (f : Pair s → ℂ) (v : Outputs I J K s) :=
  productOn f v.1.1 * productOn f v.1.2 * productOn f v.2

/-- The selected word registers agree with the arguments used in the
signed sum, including every compensating pair. -/
theorem extra_product (E : Matrix K J ℤ) (a : Args I J) (z : V K (j+1)) (f : Pair s → ℂ) :
    localProduct f (extra s E a z) =
      residual f (encShift s E a z) * fullAux (compensating f E a j) z := by
  rw [localProduct,Batch.residual,factors,Fintype.prod_sum_type]
  simp only [productOn,fullAux,extra_compensating]
  rfl

/-- On every computational basis input the ideal part of the local
product equals the requested phase. This holds pointwise in the masks,
the original shifts and the extra shifts. -/
theorem selected_product (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (x : RandomSource I J O K s (j+1)) (f : Pair s → ℂ) :
    localProduct (localGate f) (selected G H C P E x) =
      ideal x.1.1.1 * localProduct f (selected G H C P E x) := by
  rw [selected,extra_product,gate_compensated,extra_product]
  exact congrArg (fun z => z * _) (index_shifted G H (randomMap C P x.1.2) x.1.1.1 (reps x.1.1.2))

end UnitaryQFT.Encoding
