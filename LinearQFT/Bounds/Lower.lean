import LinearQFT.Fourier.Bits
import LinearQFT.Quantum.Reflection

/-!
Appendix D. We allow a stronger model for the lower bound. On a fixed history,
a charged operation need only preserve all but two *data* coordinates. It may
act arbitrarily on the workspace and depend on every computational basis bit.
Even a free operation may act on the workspace, provided it preserves every
data coordinate. Ancillas may be introduced and discarded along the history.

The workspace types at either end are singletons. The output is read on the
original data wires. Different histories need not leave the same wire alone.
-/

noncomputable section
namespace LinearQFT
open Matrix Finset

namespace Locality

variable {n : ℕ} {A B C : Type}

def Supported (S : Finset (Fin n)) (U : Op (Word n × A) (Word n × B)) : Prop :=
  ∀ y x, U y x ≠ 0 → ∀ i : Fin n, i ∉ S → bit y.1 i = bit x.1 i

theorem Supported.mul [Fintype B] {S T : Finset (Fin n)}
    {U : Op (Word n × B) (Word n × C)} {V : Op (Word n × A) (Word n × B)}
    (hu : Supported S U) (hv : Supported T V) : Supported (S ∪ T) (U * V) := by
  intro y x h i hi
  rw [Matrix.mul_apply] at h
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hu',hv'⟩ := mul_ne_zero_iff.mp hz
  simp only [mem_union, not_or] at hi
  exact (hu y z hu' i hi.1).trans (hv z x hv' i hi.2)

/-- A single complete history. Composition uses ordinary matrix
multiplication, with no intermediate normalization. -/
inductive History (n : ℕ) : {A B : Type} → Op (Word n × A) (Word n × B) → ℕ → Prop
  | free {A B : Type} {U : Op (Word n × A) (Word n × B)}
      (h : Supported ∅ U) : History n U 0
  | localOp {A B : Type} {U : Op (Word n × A) (Word n × B)} {S : Finset (Fin n)}
      (h : Supported S U) (hS : S.card ≤ 2) : History n U 1
  | compose {A B C : Type} [Fintype B] {U : Op (Word n × B) (Word n × C)}
      {V : Op (Word n × A) (Word n × B)} {r s : ℕ}
      (hv : History n V r) (hu : History n U s) : History n (U * V) (r+s)

theorem History.support {U : Op (Word n × A) (Word n × B)} {r : ℕ}
    (h : History n U r) : ∃ S, Supported S U ∧ S.card ≤ 2*r := by
  induction h with
  | free h => exact ⟨∅, h, by simp⟩
  | localOp h hs => exact ⟨_, h, hs⟩
  | compose _ _ ihv ihu =>
    obtain ⟨T,ht,hT⟩ := ihv
    obtain ⟨S,hs,hS⟩ := ihu
    exact ⟨_, hs.mul ht, (card_union_le S T).trans (by omega)⟩

/-- A bound on the number of charged operations on every branch, including
any refinement of branches used to discard auxiliary registers. -/
def RunsIn (F : Process (Word n) (Word n)) (q : ℕ) : Prop :=
  ∀ j, ∃ r ≤ q, History n (onLeft (F.K j) Unit) r

theorem untouched {K : Sq (Word n)} {r : ℕ}
    (h : History n (onLeft K Unit) r) (hr : 2*r < n) :
    ∃ i : Fin n, ∀ x : Word n, bit x i = true → (K *ᵥ basis 0) x = 0 := by
  obtain ⟨S,hs,hS⟩ := h.support
  have hc : S.card < (univ : Finset (Fin n)).card := by simpa using hS.trans_lt hr
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨i, fun x hx => ?_⟩
  rw [mul_basis]
  by_contra he
  have hh : onLeft K Unit (x,()) (0,()) ≠ 0 := by simpa [onLeft_apply] using he
  have ha := hs _ _ hh i hi
  simp [hx] at ha

theorem overlap_half {y : Ket (Word n)} (i : Fin n)
    (hy : ∀ x : Word n, bit x i = true → y x = 0) :
    2 * ‖star (plus n) ⬝ᵥ y‖^2 ≤ len y ^ 2 := by
  let v : Ket (Word n) := fun x => if bit x i then 0 else sc n
  have hv : len v ^ 2 = 1/2 := by
    have H (x : Word n) : ‖v x‖ ^ 2 =
        (if bit x i then (0 : ℝ) else 1) * ((2:ℝ)^n)⁻¹ := by
      unfold v
      cases bit x i <;> simp [norm_sc_sq]
    simp only [len_sq, H, ← sum_mul, half_words]
    field_simp
  have he : star (plus n) ⬝ᵥ y = star v ⬝ᵥ y := by
    apply sum_congr rfl
    intro x _
    by_cases h : bit x i = true
    · simp [hy x h]
    · simp [v, plus, h]
  rw [he]
  have hc := pow_le_pow_left₀ (norm_nonneg _) (cauchy v y) 2
  rw [mul_pow, hv] at hc
  linarith

end Locality

open Locality

/-- The lower bound from Theorem I.1. No independence, fixed order of gates
or uniform bound on the number of ancillas is required. -/
theorem adaptive_lower_bound {n q : ℕ} {ε : ℝ} {F : Process (Word n) (Word n)}
    (run : RunsIn F q) (err : F.DiamondLE (fourierChannel n) ε) (hε : ε < 1) :
    n ≤ 2*q := by
  by_contra! h
  have hx : TraceLE (pureState (basis (0 : Word n))) 1 := by
    simpa using TraceLE.pure (basis (0 : Word n))
  have hd := err.noRef hx
  rw [fourierChannel, Process.single_act, pure_evolve, qft_zero] at hd
  refine (not_le_of_gt hε) (error_of_low_overlap F (len_plus n) (basis 0) ?_ hd)
  intro j
  obtain ⟨r, hr, hrun⟩ := run j
  obtain ⟨i, hi⟩ := untouched hrun (by omega)
  exact overlap_half i hi

end LinearQFT
