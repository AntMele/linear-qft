import LinearQFT.Expanders.Encoding
import LinearQFT.BitCode.Canonical

/-! Interleave coordinate bits, starting with the low bit of the first coordinate. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

open Expanders

def blend : ℕ → ℕ → ℕ → Stack
  | 0,_,_ => []
  | p+1,x,y => low x :: low y :: blend p (x/2) (y/2)

@[simp] theorem blend_len (p x y : ℕ) : (blend p x y).length = p*2 := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih => simp only [blend,List.length_cons,ih]; omega

theorem bit_div (x i : ℕ) : (x/2).testBit i = x.testBit (i+1) := by
  simpa only [pow_one] using (show (x / 2^1).testBit i = x.testBit (i+1) from
    Nat.testBit_div_two_pow x i)

theorem blend_get (p x y i : ℕ) (h : i < (blend p x y).length) :
    (blend p x y)[i] =
      if i%2 = 0 then x.testBit (i/2) else y.testBit (i/2) := by
  induction p generalizing x y i with
  | zero => simp at h
  | succ p ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      have hi : i < (blend p (x/2) (y/2)).length := by simp at h ⊢; omega
      simp only [blend,List.getElem_cons_succ,ih _ _ _ hi,bit_div,
        show (i+2)/2 = i/2+1 by omega, show (i+2)%2 = i%2 by omega]

theorem index_pad (p : ℕ) (z : Point p) :
    pad (p*2) (pointIndex p z).val = blend p z.1.val z.2.val := by
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [pad_get,blend_get]
  exact index_bit z ⟨i,by simpa using hi⟩

theorem index_nat (p x y : ℕ) :
    pad (p*2) (pointIndex p (x,y)).val = blend p x y := by
  rw [index_pad]
  apply List.ext_getElem
  · simp
  intro i hi _
  have h : i / 2 < p := by simp at hi; omega
  rw [blend_get,blend_get]
  simp [ZMod.val_natCast,Nat.testBit_mod_two_pow,h]

end LinearQFT.BitCode
