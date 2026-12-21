import UnitaryQFT.Synthesis.FourierCopy

/-! The reversible scan sees precisely the distribution of the estimates
used in the classical proof. This identity is exact before gate synthesis. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Twirl Subword Dyadic Seed

variable {q k w : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def decode (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k) (y : I → Word q) :=
  scan R D y q

def Represents (G : Matrix I (Fin k) ℤ) (R : I → Row k) (q : ℕ) :=
  ∀ (t : Words q k) i, applyWords G t i = (R i).lift t

theorem error_identity {G : Matrix I (Fin k) ℤ} {R : I → Row k} (h : Represents G R q)
    (D : (I → Bool) → LinearQFT.Bits k) (hw : 28 ≤ w) (t : Words q k) :
    1 - hit (amplitudes G w) (decode R D) t = scanError R D hw t := by
  let L := independent (fun i => estimateLaw (show 0 < w by omega) ((R i).lift t))
  let E := fun e => scan R D (received R t e) q = t
  change _ = L.prob (fun e => ¬ E e)
  rw [L.prob_not E]
  congr 1
  unfold hit
  rw [← Equiv.sum_comp (Equiv.addLeft (applyWords G t))]
  refine sum_congr rfl fun e _ => ?_
  have he : Equiv.addLeft (applyWords G t) e = received R t e := by
    funext i
    exact congrArg (· + e i) (h t i)
  rw [he]
  by_cases hs : E e
  · unfold E at hs
    simp [E,decode,hs,L,independent,amplitudes,parallel,estimateLaw,received,h t,norm_prod,prod_pow]
  · unfold E at hs
    simp [E, decode,hs]

end UnitaryQFT.Readout
