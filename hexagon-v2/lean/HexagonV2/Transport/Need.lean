import HexagonV2.Transport.Degrees
import HexagonV2.Transport.Clean
import HexagonV2.Scan.Adder

/-!
# Computing the block multiplicities

Compare the two degrees, add the block size minus one in one extra
bit, and drop the low bits. The extra bit prevents modular wraparound.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Lookup
variable {h : ℕ}

theorem slice_pick (m p h : ℕ) :
    Pick (fun x : Word m => (↑(x.val / 2^h) : Word p)) := by
  let s := fun i : Fin p => if e : i.val+h < m then some (⟨i.val+h,e⟩ : Fin m) else none
  apply Pick.of_bits (A:=Word m) (B:=Word p) s
  · intro i j k
    unfold s
    split <;> split <;> simp
    intro hi hj
    exact Fin.ext (Nat.add_right_cancel (congrArg (fun x : Fin m => x.val) (hi.trans hj.symm)))
  · intro x i
    change bit (↑(x.val/2^h) : Word p) i.val = ((s i).map (fun j => bit x j.val)).getD false
    rw [bit_cast _ i.isLt,Nat.testBit_div_two_pow]
    change bit x (i.val+h) = _
    unfold s
    split
    · rfl
    · rw [bit_high x (by omega)]; rfl

def higher (z : Word p × Word p) := if z.1.val < z.2.val then z.2 else z.1

theorem higher_val (z : Word p × Word p) :
    (higher z).val = max z.1.val z.2.val := by
  unfold higher
  split <;> omega

theorem higher_cost : ∃ c, ∀ p : ℕ,
    Computes (higher (p:=p)) (c*(p+1)) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := Arithmetic.comparison_cost
  obtain ⟨b,hb⟩ := mux_cost
  refine ⟨a+b+40,fun p => ?_⟩
  have hc := (ha p).seq (Pick.fst Bool Bool).compute
  have hw := (Computes.copy (Word p × Word p)).input (Wiring.comm _ _)
  have he := (hc.fork hw).seq (hb (Word p))
  simp only [width_prod,width_word,width_bool] at he
  apply (he.mono (by ring_nf; omega) ?_).change
  · intro z
    simp [Arithmetic.verdict,higher,mux]
  · have hh := Nat.mul_le_mul_left (a+b) (Arithmetic.round_length p).2
    ring_nf at hh ⊢
    omega

def ceilWord (h : ℕ) (x : Word p) : Word p := ↑(x.val ⌈/⌉ (2^h : ℕ))

theorem ceilWord_eq (h : ℕ) (hh : h ≤ p) (x : Word p) :
    ceilWord h x =
      ↑((Arithmetic.widen (p+1) x + (↑(2^h-1 : ℕ) : Word (p+1))).val / 2^h) := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have hv := ZMod.val_lt x
  have he : x.val+(2^h-1) < 2^(p+1) := by rw [pow_succ]; omega
  rw [Arithmetic.widen,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt he,
    ceilWord,Nat.ceilDiv_eq_add_pred_div,Nat.add_sub_assoc (Nat.pow_pos (by decide : 0 < 2))]

theorem ceilWord_cost : ∃ c, ∀ h p : ℕ, h ≤ p →
    Computes (ceilWord (p:=p) h) (c*(p+1)) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := Scan.adder
  refine ⟨2*a+50,fun h p hh => ?_⟩
  have hl := (Arithmetic.pick_widen (p+1) p).compute.fork
    (Computes.const _ (↑(2^h-1 : ℕ) : Word (p+1)))
  have ht := (hl.seq (ha false (p+1))).seq (slice_pick (p+1) p h).compute
  simp only [width_word] at ht
  have hw := Nat.mul_le_mul_left a (Arithmetic.round_length (p+1)).2
  exact (ht.mono (by ring_nf; omega) (by ring_nf at hw ⊢; omega)).change
    (fun x => (ceilWord_eq h hh x).symm)

theorem need_cost : ∃ c, ∀ h p m : ℕ, h ≤ p →
    Computes (need (m:=m) (p:=p) h) (c*m*(p+1)) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := higher_cost
  obtain ⟨b,hb⟩ := ceilWord_cost
  refine ⟨a+b,fun h p m hh => ?_⟩
  have ht := (((ha p).seq (hb h p hh)).rows (Fin m)).input (split_layout _ _ _).symm
  rw [Fintype.card_fin] at ht
  apply (ht.mono (by ring_nf; omega) (by ring_nf; omega)).change
  intro x
  funext i
  change ceilWord h (higher (x.1 i,x.2 i)) = _
  rw [ceilWord,higher_val]
  rfl

end HexagonV2.Transport
