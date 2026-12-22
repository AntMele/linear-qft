import HexagonV2.Scan.Prefix
import HexagonV2.Physical.Constants
import HexagonV2.Arithmetic.Threshold

/-!
# Size and depth of the scan for a fixed state space

At each level we compute one composition per pair in parallel.
The number of pairs halves, so the total size is linear.
-/

noncomputable section
namespace HexagonV2.Scan
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem power_cost (A : Type) [Fintype A] [DecidableEq A] [Reg A] :
    ∃ c, ∀ k : ℕ, Computes (scan (A:=A) (n:=2^k)) (c*2^k) (c*(k+1)) := by
  obtain ⟨a,ha⟩ := Local.of_fun (collapse (A:=A))
  obtain ⟨b,hb⟩ := Local.of_fun (expand (A:=A))
  let c := a+b+18*width (Step A)+9
  refine ⟨c,?_⟩
  intro k
  induction k with
  | zero =>
    have hh := Computes.const (Fin (2^0) → Step A) (fun _ : Fin (2^0) => (id : Step A))
    apply (hh.change ?_).mono
    · simp [c,width_array]; omega
    · simp [c]
    · intro x
      funext i
      have hi : i.val = 0 := by omega
      simp only [scan,hi,before]
  | succ k ih =>
    rw [pow_succ]
    have h₁ := (ha.rows (Fin (2^k))).seq ih
    have h₂ := h₁.fork (Computes.copy (Fin (2^k) → Step A × Step A))
    have h₃ := (hb.rows (Fin (2^k))).input (split_layout _ _ _).symm
    have hh := ((h₂.seq h₃).input (pairs_layout _ _)).output (pairs_layout _ _).symm
    apply (hh.change ?_).mono
    · simp only [Fintype.card_fin,width_array,width_prod,c]; ring_nf; omega
    · unfold c; ring_nf; omega
    · intro x
      apply (pairs _ _).injective
      rw [Equiv.apply_symm_apply]
      exact (scan_pair x).symm

theorem cost (A : Type) [Fintype A] [DecidableEq A] [Reg A] :
    ∃ c, ∀ n : ℕ, Computes (scan (A:=A) (n:=n)) (c*(n+1)) (c*(Nat.clog 2 n+1)) := by
  obtain ⟨c,hc⟩ := power_cost A
  refine ⟨30*width (Step A)+2*c+18,?_⟩
  intro n
  let k := Nat.clog 2 n
  have hn : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hm : 2^k ≤ 2*(n+1) := (round_length n).1
  have h₁ := (pad_cost (Step A) n (2^k)).seq (hc k)
  have h₂ := take_cost (Step A) (Fin.castLE_injective hn)
  apply ((h₁.seq h₂).change ?_).mono
  · rw [Fintype.card_fin]
    have h₃ := Nat.mul_le_mul_right (width (Step A)) hm
    have h₄ := Nat.mul_le_mul_left c hm
    ring_nf at h₃ h₄ ⊢
    omega
  · change 9+c*(k+1)+9 ≤ _*(k+1)
    ring_nf; omega
  · intro x
    funext i
    exact padded_before x hn i.val i.isLt.le

end HexagonV2.Scan
