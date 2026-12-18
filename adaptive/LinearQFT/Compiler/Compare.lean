import LinearQFT.Compiler.Diamond
import LinearQFT.Circuit.Modular

/-! A sign selected by a binary threshold, implemented by a clean carry bit. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Sign
variable {w : ℕ}

def joinHigh (w : ℕ) : Word w × Bool ≃ Word (1+w) :=
  ((Equiv.prodComm _ _).trans (oneBit.symm.prodCongr (Equiv.refl _))).trans (joinEquiv 1 w)

theorem joinHigh_wire (w : ℕ) : Wiring (joinHigh w) :=
  ((Wiring.comm _ _).trans (oneBit_wire.symm.prod (Wiring.refl _))).trans (Wiring.join _ _)

theorem joined (x : Word w) (b : Bool) :
    (joinHigh w (x,b)).val = b.toNat * 2^w + x.val := by simp [joinHigh]

def add (m : ℕ) (u : Word w × Bool) :=
  (joinHigh w).symm (joinHigh w u + ((2^w-m:ℕ) : Word (1+w)))

theorem add_cost (w m : ℕ) :
    Reversible 3 (add (w := w) m) (45*(1+w)+1) (1+w+1) :=
  (add_constant le_rfl _).view (joinHigh_wire w)

theorem add_bit (m : ℕ) (hm : m ≤ 2^w) (x : Word w) :
    (add m (x,false)).2 = decide (m ≤ x.val) := by
  have hh : (joinHigh w (add m (x,false))).val = x.val + (2^w-m) := by
    have hu := ZMod.val_lt x
    have he : x.val+(2^w-m) < 2^(1+w) := by rw [pow_add,pow_one]; omega
    rw [add,Equiv.apply_symm_apply]
    have hj : joinHigh w (x,false) = (x.val : Word (1+w)) := by
      rw [← ZMod.natCast_zmod_val (joinHigh w (x,false)),joined]
      simp
    rw [hj,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt he]
  generalize he : add m (x,false) = z at hh
  rw [joined z.1 z.2] at hh
  have hz := ZMod.val_lt z.1
  cases h : z.2 <;> rw [h] at hh <;> simp only [Bool.toNat_false,Bool.toNat_true,
    zero_mul,one_mul] at hh <;> simp <;> omega

theorem clean {f : A × B → ℂ} {a : ℕ} (h : Phase 3 f g a) :
    Phase 3 (fun x => f (x,zeros B)) (g+width B) (a+width B) := by
  apply Gates.clean h.gate
  ext ⟨i,j⟩ k
  rw [diagonal_mul,mul_diagonal]
  by_cases he : i = k ∧ j = zeros B
  · obtain ⟨rfl,rfl⟩ := he
    simp [zeroIn,appendKet]
  · have hh : zeroIn A B (i,j) k = 0 := by
      by_cases hi : i = k <;> simp_all [zeroIn,appendKet]
    rw [hh,mul_zero,zero_mul]

end Sign

end LinearQFT.Compiler
