import UnitaryQFT.Small.Charge

/-! A reversible computation of the number of initial zero bits required from the uniform draw. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


theorem amount_cost (hw : 2^t = w) (hd : logSize w = t+1) (i : Fin K₀) :
    ExactWord D (fun q : Query w t m => amount q i) (4000*(t+8)) := by
  have hw' : 0 < w := hw ▸ (by positivity : 0 < (2:ℕ)^t)
  have he := width_room hw
  have hf : 259*w < 2^D := by rw [width_eq hw];nlinarith
  have hp : Projection (fun q : Query w t m => q.2.1 i) :=
    (get_proj i).comp (Projection.fst.comp Projection.snd)
  have hv : Projection (fun q : Query w t m => q.2.2) := Projection.snd.comp Projection.snd
  have hx := ExactWord.field (Projection.fst.comp hp) (by omega : t ≤ D)
  have hy := ExactWord.field (Projection.snd.comp hp) (by omega : t ≤ D)
  have hr := hx.plus hy (by
    intro q
    have := (ZMod.val_lt (q.2.1 i).1).trans_eq hw
    have := (ZMod.val_lt (q.2.1 i).2).trans_eq hw
    omega)
  have hz := (ExactWord.const (by omega : w < 2^D)).sub hr
  have hc := ExactWord.field ((get_proj i).comp (Projection.fst.comp hv))
    (by omega : logSize w+6 ≤ D)
  have hu := ExactWord.field ((get_proj i).comp (Projection.snd.comp hv))
    (by omega : logSize w+6 ≤ D)
  have hb (q : Query w t m) := (amt_bound hw hd q i).trans_lt hf
  have ha := hc.plus hu (by intro q;have := hb q;unfold amount at this;omega)
  have ht := ha.plus (ExactWord.const (by omega : 2 < 2^D))
    (by intro q;have := hb q;unfold amount at this;omega)
  have ho := hz.plus ht hb
  exact ⟨hb,ho.circuit.mono (by unfold addBudget; omega)⟩

theorem piece_cost (hm : m ≤ t) {f : Query w t m → Fin K₀ → ℕ}
    (i : Fin K₀) (hc : ExactWord D (fun q => f q i) a) :
    Computes (fun q : Query w t m => ((if i.val < q.1.val+1 then f q i else 0 : ℕ) : Word D))
      (a+1000*(t+8)) := by
  have hp : Projection (fun q : Query w t m => q.1) := Projection.fst
  have hk := (ExactWord.field hp hm).test i.val
  have h := controlled_value hk hc.circuit (0:Word D)
  convert h.mono (by rw [width_word];omega : _ ≤ a+1000*(t+8)) using 1
  funext q
  simp [Nat.lt_succ_iff]

theorem debit_cost (hw : 2^t = w) (hd : logSize w = t+1) (hm : m ≤ t) :
    ExactWord D (debit (w:=w) (t:=t) (m:=m)) (K₀*(12000*(t+8))+3000*(t+8)) := by
  have hf := sum_fits (f:=amount) hw hm (amt_bound hw hd)
  have h₁ := exactWordSum (n:=D) (I:=Fin K₀)
    (fun q : Query w t m => fun i => if i.val < q.1.val+1 then amount q i else 0)
    (fun q => (Nat.le_add_left _ _).trans_lt (hf q))
    (fun i => piece_cost (f:=amount) hm i (amount_cost hw hd i))
  have hb := fee_bound hw hd
  have hh := width_room hw
  have hg := sum_fits (f:=fun _ : Query w t m => fun _ : Fin K₀ => feeUnit w t) hw hm
    (by intro q i; exact hb.trans (Nat.mul_le_mul_right w (by decide)))
  have h₂ := exactWordSum (n:=D) (I:=Fin K₀)
    (fun q : Query w t m => fun i => if i.val < q.1.val+1 then feeUnit w t else 0)
    (fun q => (Nat.le_add_left _ _).trans_lt (hg q))
    (fun i => piece_cost (f:=fun (_ : Query w t m) (_ : Fin K₀) => feeUnit w t) hm i
      (ExactWord.const (by omega : feeUnit w t < 2^D)))
  have ht : t < w := hw ▸ Nat.lt_two_pow_self
  have hu := (ExactWord.const (by omega : m < 2^D)).plus h₂ hg
  have hv := h₁.sub hu
  rw [Fintype.card_fin] at hv
  refine ⟨hv.bound,hv.circuit.mono ?_⟩
  unfold addBudget
  ring_nf
  omega

end Small

end UnitaryQFT.Preprocessing.Wired
