import UnitaryQFT.Amplifier.Scaled
import UnitaryQFT.Listing.Uniform

/-! Last step of Lemma III.2. An error of 2⁻⁽²ᵏ⁺⁶⁾ in the scaled block suffices for joint error 2⁻ᵏ after amplification. All generated instructions are over H, T and CNOT. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open scoped Matrix.Norms.L2Operator
variable {P G K k : ℕ}

def finish (s : Source P) : Source P :=
  let v := s.workBits + space P
  let gs := scaled P s.workBits P s.gates
  ⟨space v,regroup P v (v+1) (triple P v gs)⟩

def Raw (s : Source P) (G k : ℕ) : Prop :=
  s.workBits ≤ G*P ∧ s.gates.length ≤ G*P ∧
  ‖block P s.workBits s.gates - targetScale • qft P‖ ≤ 1/(2:ℝ)^k

theorem finish_width (s : Source P) :
    (finish s).workBits = 2*s.workBits + 4*P + 3 := by
  simp only [finish,space]
  omega

theorem finish_size (s : Source P) :
    (finish s).gates.length ≤ 9*s.gates.length + 880*s.workBits + 5792*P + 1584 := by
  have h₁ := triple_size P (s.workBits+space P) (scaled P s.workBits P s.gates)
  have h₂ := scaled_size P s.workBits P s.gates
  have h₃ : space P = 2*P+1 := by unfold space;omega
  simp only [finish,regroup,List.length_map]
  omega

theorem finish_error (s : Source P) (hk : 2*k+6 ≤ P)
    (h : ‖block P s.workBits s.gates - targetScale • qft P‖ ≤ 1/(2:ℝ)^(2*k+6)) :
    Acts (finish s).gates (line (finish s).workBits) (line (finish s).workBits)
      (qft P) (1/(2:ℝ)^k) := by
  apply triple_error (n:=P) (w:=s.workBits+space P) (scaled P s.workBits P s.gates)
    (qft_iso P) (by positivity)
  have hh := scaled_half s.gates hk h
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 20)).trans ?_
  rw [pow_add,mul_comm 2 k,pow_mul,div_pow]
  field_simp
  norm_num

def factorG (G : ℕ) := 900*G+8000

theorem finish_spec {s : Source P} (hk : 2*k+6 ≤ P) (h : Raw s G (2*k+6)) :
    (finish s).Spec (factorG G) k := by
  refine ⟨?_,?_,finish_error s hk h.2.2⟩
  · rw [finish_width,factorG,add_mul,mul_assoc]
    have := h.1
    omega
  · apply (finish_size s).trans
    rw [factorG,add_mul,mul_assoc]
    have := h.1
    have := h.2.1
    omega

def RawGenerator (f : ∀ P : ℕ, Source P) (K G : ℕ) : Prop :=
  ∀ P k : ℕ, (∃ p : ℕ, P = 2^p) → K*(k+1) ≤ P → Raw (f P) G k

def close (f : ∀ P : ℕ, Source P) (P : ℕ) := finish (f P)

theorem RawGenerator.shorten {f : ∀ P : ℕ, Source P} (h : RawGenerator f K G) (hk : 0 < K) :
    ShortGenerator (close f) (7*K) (factorG G) := by
  intro P k hp hs
  have hb : K*(2*k+6+1) ≤ P :=
    le_trans (Nat.mul_le_mul_left K (by omega : 2*k+6+1 ≤ 7*(k+1)))
      (by rw [←mul_assoc,mul_comm K];exact hs)
  have := (Nat.le_mul_of_pos_left _ hk).trans hb
  exact finish_spec (by omega) (h P _ hp hb)

end UnitaryQFT.Preprocessing.Amplifier
