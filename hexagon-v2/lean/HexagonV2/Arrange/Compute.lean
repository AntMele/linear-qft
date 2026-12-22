import HexagonV2.Arrange.Signed

/-!
# The two shifts and the full-width additions
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem left_cost (q g : ℕ) :
    Computes (positivePart (q:=q) (g:=g)) (10*((g+1)*q)) 9 := by
  have h := (pad_cost (Word q) g (g+1)).output (back_layout q _)
  rw [width_word] at h
  exact h

theorem right_cost :
    ∃ c, ∀ q g : ℕ, Computes (negativePart (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨c,hc⟩ := sign_cost
  refine ⟨c+40,?_⟩
  intro q g
  have h := ((((hc q).rows (Fin g)).seq (pad_cost (Word q) g (g+1))).seq
    (pad_cost (Word q) (g+1) (g+2))).output (back_layout q _)
  exact (h.seq (trim_cost q _ (g+1))).mono
    (by simp only [Fintype.card_fin,width_word]; ring_nf; omega) (by ring_nf; omega)

theorem wide_add {c : ℕ} (h : Adder c) (q n : ℕ) :
    Moves (fun z : Wide q n × Wide q n => (z.1,z.2+z.1))
      (c*(q*n+1)) (c*(Nat.clog 2 (q*n)+1)) := by
  apply ((h (q*n)).view ((binary_layout q n).prod (binary_layout q n))).change
  intro z
  change ((binary q n).symm (binary q n z.1),
      (binary q n).symm (binary q n z.2 + binary q n z.1)) = _
  rw [← map_add]
  simp

theorem wide_sub {c : ℕ} (h : Adder c) (q n : ℕ) :
    Moves (fun z : Wide q n × Wide q n => (z.1,z.2-z.1))
      (7*(c*(q*n+1))) (7*(c*(Nat.clog 2 (q*n)+1))) := by
  obtain ⟨f,hf,he⟩ := (wide_add h q n).inverse
  apply hf.change
  intro z
  simpa only [sub_add_cancel] using he (z.1,z.2-z.1)

theorem qlog (hg : g+1 ≤ 2^q) : Nat.clog 2 (q*(g+1)) ≤ 2*q := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le hg

def accumulate (x : In q g) : In q g := (x.1 + (carry x.2 : Wide q (g+1)),x.2)

theorem accumulate_move :
    ∃ c, ∀ q g : ℕ, g+1 ≤ 2^q → Moves (accumulate (q:=q) (g:=g))
      (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨a,ha⟩ := right_cost
  obtain ⟨b,hb⟩ := Scan.inplace
  refine ⟨40*a+18*b+800,?_⟩
  intro q g hg
  have p := (left_cost q g).act (k:=fun w v => v+w) (wide_add hb q (g+1))
  have r := (ha q g).act (k:=fun w v => v-w) (wide_sub hb q (g+1))
  have he := Nat.mul_le_mul_left b (qlog hg)
  have f := (p.seq r).view (Wiring.comm (Wide q (g+1)) (Row q g))
  apply (f.change ?_).mono
  · ring_nf; omega
  · ring_nf at he ⊢; omega
  · intro x
    change (x.1+positivePart x.2-negativePart x.2,x.2) = _
    rw [accumulate,split_carry,add_sub_assoc]

end HexagonV2.Arrange
