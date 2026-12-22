import HexagonV2.Transport.Budget

/-!
# From the three phases to a physical computation

The external computation may clear inactive payloads first. It returns
the data, a single validity bit, and the mask of charged bits.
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

theorem slots_pos (s k : ℕ) : 0 < slots s k := by unfold slots; positivity

theorem log_width (h : n ≤ c * slots s k) : Nat.clog 2 n ≤ c+s+k := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add,pow_add,mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

theorem log_step (w : ℕ) : Nat.clog 2 (w+1) ≤ Nat.clog 2 w + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ]
  have hw := Nat.le_pow_clog (by decide : 1 < 2) w
  have hp : 0 < 2^Nat.clog 2 w := by positivity
  omega

def allowance (s c a b : ℕ) := (2^s+1)*(a+100+(b+40)*(c+s+1))

theorem allowance_width (s c a b k : ℕ) :
    c * slots s k ≤ allowance s c a b * 2^k := by
  unfold slots allowance
  ring_nf
  omega

theorem allowance_price (s c a b : ℕ) : c ≤ allowance s c a b := by
  unfold allowance
  ring_nf
  omega

namespace Script

variable {X Y Z Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q] {P : Script X Y Q}

def pre (P : Script X Y Q) (f : Z → X) : Script Z Y Q where
  W := P.W
  H := P.H
  grow := P.grow
  stage z := P.stage (f z.1,z.2)
  check := P.check

omit [Reg X] [DecidableEq X] [Fintype X] [Reg Y] [DecidableEq Y] [Fintype Y]
  [Reg Z] [DecidableEq Z] [Fintype Z] [Fintype Q] [DecidableEq Q] in
theorem Answers.pre {f : Z → X} {z : Z} {y : Y} {a v : Q}
    (h : P.Answers (f z) y a v) : (P.pre f).Answers z y a v := h

omit [Fintype Q] in
theorem Cost.pre {f : Z → X} (h : P.Cost g a d b) (hf : Computes f m n) :
    (P.pre f).Cost (g+m+width P.W*9) a (max n 9+d) b := by
  obtain ⟨i,j,k,hg,h₁,h₂,h₃⟩ := h
  exact ⟨_,_,_,by omega,h₁,(hf.tensor (Computes.copy P.W)).seq h₂,h₃⟩

def render (P : Script X Y Q) (f : Z → X) (z : Z × Q) :=
  P.verified (f z.1,z.2)

theorem Many.render {f : Z → X} (h : P.Many (slots s k) k w c)
    (hc : Certifier b) (hf : Computes f (span (slots s k) k w a) (time a k w))
    (hx : width X ≤ slots s k * (w+1)) (hy : width Y ≤ slots s k * (w+1)) :
    Computes (P.render f)
      (allowance s c a b * 2^k * (w+k+1)) (time (allowance s c a b) k w) := by
  have hh := (hf.tensor (Computes.copy Q)).seq (h.cost.verified hc)
  refine hh.mono ?_ ?_
  · have hq := h.width_le
    have hu := Nat.mul_le_mul_left (b+20) (Nat.add_le_add_right hq 1)
    have hv := slots_pos s k
    have hb := Nat.le_mul_of_pos_right b hv
    unfold slots at hx hy hq hu hv hb
    unfold allowance span slots
    ring_nf at hx hy hq hu hv hb ⊢
    omega
  · have hl := Nat.mul_le_mul_left b (Nat.add_le_add_right (log_width h.width_le) 1)
    unfold allowance fans time
    ring_nf at hl ⊢
    omega

end Script

end HexagonV2.Transport
