import HexagonV2.Ports.Ledger
import HexagonV2.Arithmetic.Total

/-!
# Charging every field without overflow

No validity test is assumed here. Even an unrecognized label uses a
p-bit word index and a (p+5)-bit scalar index, so the complete sum
fits in the allotted 8p bits.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open HexagonV2.Transport HexagonV2.Marks

variable {p q t g m D h u v w n H k a b c s r e B : ℕ}
  {A : Type} [Reg A] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Atoms

def dueWord (q : ℕ) (z : Records n H p) : Word (8*p) := ↑(due q z)

theorem amount_upper (Z : Setup p q t g s c r e B) (a : Field p) :
    amount q a ≤ 64*2^(2*p) := by
  have hp := Nat.lt_two_pow_self (n:=p)
  have hp' : 1 ≤ 2^p := by omega
  have hq : q ≤ 2^p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos g)).trans_eq Z.scale
  have hh : q*word a.2.2.1 ≤ 2^p*2^p := Nat.mul_le_mul hq (ZMod.val_lt _).le
  have hd : a.2.2.2.val < 2^p * 2^5 :=
    (ZMod.val_lt a.2.2.2).trans_eq (pow_add _ _ _)
  have hz : 2^p ≤ 2^p*2^p := Nat.le_mul_of_pos_right _ hp'
  rw [two_mul,pow_add]
  unfold amount exponent cost
  split_ifs <;> omega

theorem Setup.slot_count (Z : Setup p q t g s c r e B) :
    (2^s*2^Z.k)*2^Z.h ≤ 2^(2*p) := by
  have hh := Nat.le_mul_of_pos_right ((2^s*2^Z.k)*2^Z.h) (Nat.succ_pos Z.u)
  exact (hh.trans Z.slots).trans (Nat.pow_le_pow_right (by decide) Z.address)

theorem dueWord_val (Z : Setup p q t g s c r e B)
    (z : Records (2^s*2^Z.k) (2^Z.h) p) : (dueWord q z).val = due q z := by
  rw [dueWord,ZMod.val_natCast,Nat.mod_eq_of_lt]
  calc
    due q z ≤ ∑ _ : Fin (2^s*2^Z.k), ∑ _ : Fin (2^Z.h), 64*2^(2*p) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => amount_upper Z _
    _ = (2^s*2^Z.k)*2^Z.h * (64*2^(2*p)) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]
    _ ≤ 2^(2*p) * (64*2^(2*p)) := Nat.mul_le_mul_right _ Z.slot_count
    _ < 2^(8*p) := by
      rw [show (64:ℕ)=2^6 by decide,←pow_add,←pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by have := Z.large; omega)

private theorem sum_bound {N a : ℕ} (hN : n*H*(p+1) ≤ N) (hn : 0 < n) (hH : 0 < H) :
    n * (a*((H+1)*(8*p+1))) + a*((n+1)*(8*p+1)) ≤ 32*a*N := by
  have hn' : n+1 ≤ 2*(n*H) := by have := Nat.le_mul_of_pos_right n hH; omega
  calc
    _ ≤ n * (a*((2*H)*(8*(p+1)))) + a*((2*(n*H))*(8*(p+1))) := by
      gcongr <;> omega
    _ = 32*a*(n*H*(p+1)) := by ring
    _ ≤ 32*a*N := Nat.mul_le_mul_left _ hN

private theorem sum_depth {a : ℕ} (hp : 16 ≤ p) (hH : H ≤ 2^p) (hn : n ≤ 2^(2*p)) :
    a*(Nat.clog 2 H + 8*p + 1) + a*(Nat.clog 2 n + 8*p + 1) ≤ 32*a*p := by
  have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hH
  have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
  rw [← mul_add,show 32*a*p=a*(32*p) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Setup.slot_volume (Z : Setup p q t g s c r e B) :
    (2^s*2^Z.k)*2^Z.h*(p+1) ≤ B*2^p :=
  (Nat.mul_le_mul_left _ (show p+1 ≤ Z.u+1 by have := Z.globalSize; omega)).trans
    (Z.slots.trans Z.globalBound)

theorem amount_cost {f : ℕ} (hf : FieldCost f) : ∃ C : ℕ,
    ∀ {p q t g s c r e B : ℕ} (Z : Setup p q t g s c r e B),
      Computes (dueWord (n:=2^s*2^Z.k) (H:=2^Z.h) (p:=p) q) (C*(B*2^p)) (C*p) ∧
      Computes (labels (n:=2^s*2^Z.k) (H:=2^Z.h) (p:=p)) (C*(B*2^p)) (C*p) := by
  obtain ⟨a,ha⟩ := Arithmetic.total_cost
  refine ⟨4*f+32*a,?_⟩
  intro p q t g s c r e B Z
  let n := 2^s*2^Z.k
  let H := 2^Z.h
  obtain ⟨hh,_,_,hv,hl⟩ := hf (n:=n) Z.large Z.span Z.scale Z.qdyad Z.divides Z.coarse
    Z.globalSize Z.address Z.hh
  have hw := hh.seq (((hv.rows (Fin H)).seq (ha H (8*p))).rows (Fin n))
  have hs := hw.seq (ha n (8*p))
  have ht := hh.seq ((hl.rows (Fin H)).rows (Fin n))
  simp only [Fintype.card_fin] at hs ht
  have hN : n*H*(p+1) ≤ B*2^p := Z.slot_volume
  have hn : n ≤ 2^(2*p) := (Nat.le_mul_of_pos_right _ (show 0 < H by unfold H; positivity)).trans
    Z.slot_count
  have hH : H ≤ 2^p := Nat.pow_le_pow_right (by decide) Z.hh
  have h₁ := Nat.mul_le_mul_left f hN
  have h₂ := Nat.mul_le_mul_left f (show p+1 ≤ 2*p by have := Z.large; omega)
  constructor
  · have hg := sum_bound (a:=a) hN (by unfold n; positivity) (by unfold H; positivity)
    have hd := sum_depth (a:=a) Z.large hH hn
    refine (hs.mono ?_ ?_).change ?_
    · change f*(n*H*(p+1)) + n*(H*(f*(p+1)) + a*((H+1)*(8*p+1))) +
        a*((n+1)*(8*p+1)) ≤ _
      ring_nf at h₁ hg ⊢
      omega
    · ring_nf at h₂ hd ⊢
      omega
    · intro z
      simp only [dueWord,due,charge,Nat.cast_sum]
      rfl
  · refine ht.mono ?_ ?_
    · change f*(n*H*(p+1)) + n*(H*(f*(p+1))) ≤ _
      ring_nf at h₁ ⊢
      omega
    · ring_nf at h₂ ⊢
      omega

end HexagonV2.Ports
