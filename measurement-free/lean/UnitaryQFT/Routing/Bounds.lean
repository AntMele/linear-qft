import UnitaryQFT.Routing.Send

/-! The counters never overflow, including on rejected inputs. The bound also covers the slots left unoccupied by the replication circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def width (p : ℕ) := 3*p+8
def limit (p : ℕ) := 2^(3*p)

theorem room (p : ℕ) : 2^width p = 256*limit p := by
  rw [width,pow_add,limit,mul_comm]
  rfl

theorem digits (p : ℕ) : 2^p ≤ limit p :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem limit_pos (p : ℕ) : 0 < limit p := by unfold limit; positivity

theorem boundSum {f : Fin n → ℕ} (hn : n ≤ 2^(2*p)) (h : ∀ i, f i ≤ a*2^p) :
    (∑ i, f i) ≤ a*limit p := by
  calc
    _ ≤ ∑ _i : Fin n, a*2^p := sum_le_sum fun i _ => h i
    _ = n*(a*2^p) := by simp
    _ ≤ 2^(2*p)*(a*2^p) := Nat.mul_le_mul_right _ hn
    _ = a*limit p := by rw [limit,show 3*p = 2*p+p by omega,pow_add]; ring

theorem pop_le (x : Marks m) : Gaps.pop x ≤ m := by
  simp [Gaps.pop]
  exact (card_filter_le _ _).trans (by simp)

theorem need_fits (hk : k < p) (hm : m ≤ 2^p) (y : Form m k) :
    need y < 2^width p := by
  have hn := hm.trans (Nat.pow_le_pow_right (by decide) (show p ≤ 2*p by omega))
  have hl (i : Fin m) (j : Fin 3) : size (tickets (y i) j) ≤ 2^p := by
    rw [size_val]
    exact (ZMod.val_lt _).le.trans (Nat.pow_le_pow_right (by decide) hk)
  rw [need,room]
  have h := limit_pos p
  refine (boundSum (a:=3) hn (fun i => ?_)).trans_lt (by omega)
  exact (sum_le_sum (s:=univ) (fun j _ => hl i j)).trans (by simp)

theorem header_fits (hk : k < p) (hm : m ≤ 2^p) (y : Form m k) :
    Lottery.fee (p+1) y + overhead y ≤ 16 * limit p := by
  have he := (pop_le (chosen y)).trans hm
  have hl := he.trans (digits p)
  have ht := overhead_le y
  have hp := Nat.lt_two_pow_self (n:=p)
  have h₀ : (Lottery.bits k+(p+1)) ≤ 11*2^p := by unfold Lottery.bits;omega
  have hx := Nat.mul_le_mul h₀ he
  rw [mul_assoc, ←pow_add] at hx
  have hf : 2^(p+p) ≤ limit p := Nat.pow_le_pow_right (by decide) (by omega)
  have := digits p
  rw [Lottery.fee,mul_add,mul_one]
  rw [add_mul] at hx
  omega

variable {v : Jobs n p s t} (hn : n ≤ 2^(2*p)) (z : Rolls n p s t)

include hn in
theorem drawn : draws v z ≤ 4*limit p := by
  refine boundSum hn fun i => ?_
  have := Nat.lt_two_pow_self (n:=p)
  split
  · cases Lottery.select (z i).1 <;> simp only [Strips.coins] <;> omega
  · omega

include hn in
theorem price_fits (hb : b ≤ p) : Events.debit b v z < 2^width p := by
  rw [room]
  have := limit_pos p
  refine (boundSum (a:=97) hn (fun i => ?_)).trans_lt (by omega)
  have hp := Nat.lt_two_pow_self (n:=p)
  split
  · cases hh : Lottery.select (z i).1 with
    | none => simp only [Strips.price]; omega
    | some u =>
      have := ZMod.val_lt u.2
      simp only [Strips.price,delay]
      omega
  · omega

include hn in
theorem spent_fits (hk : s+t < p) (hm : m ≤ 2^p) (y : Form m (s+t)) :
    spent y v z < 2^width p := by
  rw [room,spent]
  have := limit_pos p
  have := header_fits hk hm y
  have := drawn (v:=v) hn z
  omega

end Routing

end UnitaryQFT.Preprocessing.Wired
