import LinearQFT.Compiler.Budget

/-! Compile any linear-size adaptive program of logarithmic phase precision with constant overhead. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Scaling Filter

variable {G R P d n s : ℕ} {ε : ℝ}

def overhead (G R P d : ℕ) :=
  200000*(d+9)^2 + (9*G+3*R) + stepPrice*16*(3*P*G+(d+8)) + 2

theorem setup_bound (h : slots (P*bits n) (window n)*bits n^2 ≤ n) :
    slots (P*bits n) (window n) * (2*singlePrice (stateDigits d n)) ≤
      200000*(d+9)^2*n := by
  let L := slots (P*bits n) (window n)
  have he : stateDigits d n + 1 ≤ (d+9)*bits n := by
    unfold stateDigits
    nlinarith [bits_one n]
  calc
    _ ≤ L * (2 * (100000*(stateDigits d n + 1)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (single_price_bound _))
    _ ≤ L * (2 * (100000*((d+9)*bits n)^2)) := by gcongr
    _ = 200000*(d+9)^2*(L*bits n^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem price_bound (G R d : ℕ) (hn : 0 < n)
    (h : slots (P*bits n) (window n)*bits n^2 ≤ n) :
    price (G*n) (R*n) (P*bits n) (window n) (3*P) (stateDigits d n) ≤
      overhead G R P d * n := by
  have hw : stateDigits d n ≤ (d+8)*n := Nat.mul_le_mul_left _ (bits_self hn)
  unfold price
  calc
    _ ≤ 200000*(d+9)^2*n + (9*(G*n)+3*(R*n)) +
        stepPrice*fuel (3*P*(G*n)) ((d+8)*n) + n*2 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
        (setup_bound h) _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16
          (Nat.add_le_add_left hw _)))) (Nat.mul_le_mul_right _ (slots_le h))
    _ = _ := by unfold overhead fuel; ring

theorem linear {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
    [Reg B] [Fintype B] [DecidableEq B] {F : Process A B}
    (hn : 2 ≤ n) (h : Accuracy n d ε) (hs : slots (P*bits n) (window n)*bits n^2 ≤ n)
    (hf : Program (P*bits n) F (G*n) s (R*n)) :
    Compiled F (overhead G R P d * n) (ε/2) :=
  (compile hf (window_enough P hn) (stateDigits_min n d)).mono
    (price_bound G R d (by omega) hs) (noise_bound (by omega) h (slots_le hs))

end LinearQFT.Compiler
