import UnitaryQFT.Aligned.Groups
import UnitaryQFT.Lottery.Distribution

/-! Independent choices in the occupied slots produce the requested powers, even when the replication network has reordered the records. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


open Sampling

theorem repeated {z : BatchRows m p A} {v : Tray n p A} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (h : Copies (groups d z) v) (u : A → ℂ) :
    (∏ i, ∏ j : Fin (2^d), if live (line v i) j then u (v.2 i).2.2 else 1) =
      ∏ i, u (z.2 i) ^ (z.1 i).val := by
  let F (t : Word p × Fields p A) :=
    ∏ j : Fin (2^d), if live (true,t) j then u t.2.2 else 1
  have he := congrArg Additive.toMul (h (fun t => Additive.ofMul (F t)))
  have hz : Additive.toMul (0:Additive ℂ) = 1 := rfl
  have hm (x : ℂ) : Additive.toMul (Additive.ofMul x) = x := rfl
  simp only [Replicate.weight,Replicate.ordered,Tiles.to_product,apply_ite Additive.toMul,hm,hz] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine prod_congr rfl fun i _ => ?_
    cases hi : v.1 i
    · simp [line,live,hi]
    · simp [line,hi,F]
  · refine prod_congr rfl fun i _ => ?_
    simpa only [amount,groups,ite_true,F] using slot_count hp hd (z.1 i) (z.2 i) (u (z.2 i))

abbrev Tape (n d : ℕ) (D : Type) := Fin n → Fin (2^d) → D

noncomputable def sample (v : Tray n p A) (u : A → D → ℂ) (t : Tape n d D) :=
  ∏ i, ∏ j, if live (line v i) j then u (v.2 i).2.2 (t i j) else 1

theorem distribution [Fintype D] [Nonempty D] {z : BatchRows m p A} {v : Tray n p A}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (h : Copies (groups d z) v) (u : A → D → ℂ) :
    avg (sample (d:=d) v u) = ∏ i, avg (u (z.2 i)) ^ (z.1 i).val := by
  let w (i : Fin n) (j : Fin (2^d)) (t : D) :=
    if live (line v i) j then u (v.2 i).2.2 t else 1
  have ha (i : Fin n) := Lottery.avg_prod (X:=fun _ => D) (w i)
  have he := Lottery.avg_prod (X:=fun _ : Fin n => Fin (2^d) → D)
    (fun i t => ∏ j, w i j (t j))
  refine he.trans (Eq.trans ?_ (repeated hp hd h (fun x => avg (u x))))
  refine prod_congr rfl fun i _ => (ha i).trans (prod_congr rfl fun j _ => ?_)
  cases hj : live (line v i) j <;> simp only [w,hj,Bool.false_eq_true,ite_true,ite_false,avg_constant]

theorem number {z : BatchRows m p A} {v : Tray n p A} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (h : Copies (groups d z) v) :
    (∑ i, ∑ j : Fin (2^d), if live (line v i) j then 1 else 0) = Multiplicity.degree z.1 := by
  have he := repeated hp hd h (fun _ => (2:ℂ))
  have hl (b : Bool) : (if b then (2:ℂ) else 1) = 2^(if b then 1 else 0 : ℕ) := by
    cases b <;> simp
  simp only [hl,prod_pow_eq_pow_sum] at he
  have hnorm := congrArg norm he
  simp only [norm_pow,Complex.norm_ofNat] at hnorm
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective hnorm

end Aligned

end UnitaryQFT.Preprocessing.Wired
