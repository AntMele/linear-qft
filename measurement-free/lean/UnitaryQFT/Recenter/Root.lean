import UnitaryQFT.Fast.Complexity
import UnitaryQFT.Recenter.Tabulate

/-! A high-precision version of the same integer square-root
construction used for the small center. Only the last sine
coordinate needs a general product outside the square roots. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

open Fast
variable {a : ℕ}

def cosine (a k : ℕ) : ℕ → Charged ℕ
  | 0 => ⟨0,scan (2^a)⟩
  | i+1 =>
    let u := cosine a k i
    let x := (2 <<< (k+k)) + (u.out <<< k)
    let r := Fast.sqrt a x
    ⟨r.out,u.cost+r.cost+scan (2^a)⟩

def compute (a s t : ℕ) : Charged Gaussian :=
  let k := Root.bits s t
  let c := cosine a k (s-2)
  let q := multiply a c.out c.out
  let y := Fast.sqrt a ((4 <<< (k+k)) - q.out)
  ⟨⟨c.out,y.out⟩,c.cost+q.cost+y.cost+2*scan (2^a)⟩

theorem cosine_correct (h : 2*k+2 ≤ 2^a) (i : ℕ) :
    (cosine a k i).out = Root.cosine (2^k) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [cosine,ih,Nat.shiftLeft_eq,pow_add,Root.cosine]
    rw [mul_comm (Root.cosine ..),←mul_assoc]
    apply Fast.sqrt_correct
    calc
      _ ≤ 4*(2^k*2^k) := by
        have := Nat.mul_le_mul_left (2^k) (Root.cosine_le (2^k) i)
        nlinarith
      _ = 2^(2*k+2) := by rw [pow_add _ _ 2,two_mul,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem compute_eq {t : ℕ} (h : 2*Root.bits s t+2 ≤ 2^a) :
    (compute a s t).out = Root.approximate s t := by
  let k := Root.bits s t
  have hc : Root.cosine (2^k) (s-2) ≤ 2^(2^a) := by
    refine (Root.cosine_le ..).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  simp only [compute,cosine_correct h,Nat.shiftLeft_eq,
    Root.approximate,Root.sine]
  have hw : 4*2^(k+k) = (2*2^k)^2 := by rw [pow_add]; ring
  have he : 4*2^(k+k) ≤ 2^(2^a) := by
    rw [show 4=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have he' := Fast.sqrt_correct
    ((Nat.sub_le _ ((Root.cosine (2^k) (s-2))^2)).trans he)
  rw [multiply_valid a _ hc _ hc,←sq (Root.cosine ..),he',hw]

theorem cosine_budget {c w : ℕ} (h : ∀ X, (Fast.sqrt a X).cost ≤ c)
    (hw : scan (2^a) ≤ w) (k i : ℕ) :
    (cosine a k i).cost ≤ w+i*(c+w) := by
  induction i with
  | zero => simpa [cosine] using hw
  | succ i ih =>
    simp only [cosine,Nat.succ_mul,←add_assoc]
    exact Nat.add_le_add (Nat.add_le_add ih (h _)) hw

theorem compute_budget :
    ∃ B : ℕ, ∀ a s t : ℕ, (compute a s t).cost ≤ (s+1)*B*time a 17 := by
  obtain ⟨A,hA⟩ := sqrt_budget
  obtain ⟨C,hC⟩ := scan_bound
  obtain ⟨D,hD⟩ := multiply_budget
  refine ⟨A+6*C+D,fun a s t => ?_⟩
  have hw : scan (2^a) ≤ 2*C*time a 17 := by
    refine (hC _).trans ?_
    have he := raise a (by decide : 0 ≤ 17)
    rw [time,pow_zero,mul_one] at he
    have hh : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hm (x y : ℕ) : (multiply a x y).cost ≤ D*time a 17 := by
    refine (hD a x y).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (raise _ (by decide))
  simp only [compute]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cosine_budget (hA a) hw ..)
    (hm ..)) (hA a _)) (Nat.mul_le_mul_left _ hw)).trans ?_
  have h₀ := Nat.mul_le_mul_right (A*time a 17+2*C*time a 17) (Nat.sub_le s 2)
  linarith [Nat.zero_le (s*C*time a 17),Nat.zero_le (s*D*time a 17)]

end UnitaryQFT.Preprocessing.Calibration.Recenter
