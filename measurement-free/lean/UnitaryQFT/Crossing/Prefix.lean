import UnitaryQFT.Crossing.Approximation

/-! The first slot also pays for drawing the degree and for the choice between the constant and positive degrees. All subsequent slots use the same fixed price. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}


def ask (p q i : ℕ) := if i = 0 then bitsPaid p q - (p+6) else bitsPaid p q

abbrev Tickets (k p q : ℕ) := (Fin k → Word q) × Rows k p q

def clean (p : ℕ) (u : Fin k → Word q) := ∀ i, silent (ask p q i.val) (u i)
instance (p : ℕ) (u : Fin k → Word q) : Decidable (clean p u) := by
  unfold clean
  infer_instance

noncomputable section

def sample (K : ℕ) (x : Tickets k p q) :=
  if clean p x.1 ∧ work x.2 ≤ K then ∏ i, base (x.2 i) else 0

theorem ask_short (p q i : ℕ) : ask p q i ≤ q := by
  unfold ask bitsPaid amount gain debit
  split <;> omega

theorem ask_sum (h : Ready p q) (hk : 0 < k) :
    (∑ i : Fin k, ask p q i.val) + (p+6) = k*bitsPaid p q := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ]
    simp only [ask,Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.succ_mul]
    have := credit h
    omega

theorem quiet (p q k : ℕ) (v : ℂ) :
    avg (fun u : Fin k → Word q => if clean p u then v else 0) =
      v / 2^(∑ i : Fin k, ask p q i.val) := by
  have he (u : Fin k → Word q) :
      (if clean p u then v else 0) =
      v * ∏ i, (if silent (ask p q i.val) (u i) then (1:ℂ) else 0) := by
    simp [Fintype.prod_ite_zero,clean]
  simp only [he,avg_mul]
  rw [Lottery.avg_prod (X:=fun _ : Fin k => Word q)
    (fun i z => if silent (ask p q i.val) z then (1:ℂ) else 0)]
  simp only [silent_avg (ask_short p q _),prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum]
  ring

theorem sample_avg (h : Ready p q) (hk : 0 < k) (K : ℕ) :
    avg (sample (K:=K) (k:=k) (p:=p) (q:=q)) =
      2^(p+6) * avg (kept (k:=k) (p:=p) (q:=q) K) := by
  rw [←avg_equiv (Equiv.prodComm _ _) (fun z : Rows k p q × (Fin k → Word q) =>
    sample K (z.2,z.1)) (sample K) (fun _ => rfl),avg_pairs,←avg_mul]
  apply congrArg avg
  funext z
  by_cases hw : work z ≤ K
  · simp only [sample,hw,and_true,quiet,kept,ite_true,batch,row,prod_div_distrib,prod_const,
      card_univ,Fintype.card_fin,←pow_mul,mul_comm (bitsPaid p q) k,←ask_sum h hk,pow_add]
    field_simp
  · simp [sample,hw,avg_constant,kept]
end

end Crossing

end UnitaryQFT.Preprocessing.Wired
