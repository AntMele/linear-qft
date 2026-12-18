import LinearQFT.Expanders.Raw
import LinearQFT.Fourier.Bits

/-! Consecutive pairs of bits encode the two coordinates of a torus point. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

def weave (p : ℕ) (z : Point p) : Bits (p*2) :=
  fun i => if i.val % 2 = 0 then bit z.1 (i.val/2) else bit z.2 (i.val/2)

def even (i : Fin p) : Fin (p*2) := ⟨i.val*2,by omega⟩
def odd (i : Fin p) : Fin (p*2) := ⟨i.val*2+1,by omega⟩

theorem weave_left {p : ℕ} (z : Point p) (j : Fin p) :
    weave p z (even j) = bit z.1 j.val := by simp [weave,even]

theorem weave_right {p : ℕ} (z : Point p) (j : Fin p) :
    weave p z (odd j) = bit z.2 j.val := by
  simp only [weave,odd]
  rw [if_neg (by omega),show (j.val * 2 + 1)/2 = j.val by omega]

theorem weave_bijective (p : ℕ) : Function.Bijective (weave p) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro x y h
    refine Prod.ext ((bitsEquiv p).injective ?_) ((bitsEquiv p).injective ?_)
    · funext i
      simpa only [bitsEquiv_apply,weave_left] using congrFun h (even i)
    · funext i
      simpa only [bitsEquiv_apply,weave_right] using congrFun h (odd i)
  · rw [card_point,mul_comm]
    simp [Bits]

def wordFin (p : ℕ) : Word p ≃ Fin (2^p) where
  toFun x := ⟨x.val,ZMod.val_lt x⟩
  invFun x := x.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])

def pointIndex (p : ℕ) : Point p ≃ Fin (2^(p*2)) :=
  ((Equiv.ofBijective (weave p) (weave_bijective p)).trans (bitsEquiv _).symm).trans
    (wordFin _)

theorem index_bit (z : Point p) (j : Fin (p*2)) :
    (pointIndex p z).val.testBit j.val = weave p z j :=
  congrFun ((bitsEquiv (p*2)).apply_symm_apply (weave p z)) j

def count (p r : ℕ) := 2^(p*2)*slots r
def rows (p r : ℕ) := (32 * 2^(p*2)) * (32 * bins r)

def labelIndex (r : ℕ) : Label r ≃ Fin (slots r) := Fintype.equivFin _

def leftIndex (p r : ℕ) : Column p r ≃ Fin (count p r) :=
  ((pointIndex p).prodCongr (labelIndex r)).trans finProdFinEquiv

def rightIndex (p r : ℕ) : Row p r ≃ Fin (rows p r) :=
  (((((Equiv.refl Axis).prodCongr (pointIndex p)).trans finProdFinEquiv)).prodCongr
    finProdFinEquiv).trans finProdFinEquiv

def portIndex : Port ≃ Fin 1024 := finProdFinEquiv

theorem count_power (p r : ℕ) : count p r = 2^(96*r + p*2) := by
  rw [count,slots_power,mul_comm,pow_add]

theorem rows_power {r : ℕ} (p : ℕ) (hr : 0 < r) : rows p r = 2^(96*r-2+p*2) := by
  rw [rows,bins,show 96*r-2+p*2 = (5+p*2)+(5+(96*r-12)) by omega,
    pow_add, pow_add _ 5, pow_add _ 5]
  rfl

theorem rows_room {r : ℕ} (p : ℕ) (hr : 0 < r) : 4*rows p r = count p r := by
  rw [count,rows,bins_eq hr]; ring

end LinearQFT.Expanders
