import HexagonV2.Mean.Diagonal
import HexagonV2.Switch.Run

/-!
# Reserving seven outcomes for the constant term

On the last outcome the two weighted tests surround the call to the
Fourier layer. Both tests read the same three bits.
-/

noncomputable section
namespace HexagonV2.Mean
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Simulation HexagonV2.Correction
open scoped ComplexConjugate
open UnitaryQFT.Preprocessing.Wired.Sampling


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


open HexagonV2.Switch

def branch (v : Word 3) := decide (v = 0)

def mix (f : A → ℂ) (z : A × Word 3) : ℂ :=
  if branch z.2 then f z.1 else 1

omit [Fintype A] [Reg A] [DecidableEq A] in
theorem mix_avg (f r : A → ℂ) (x y : A) :
    avg (fun z => mix f (x,z) * mix r (y,z)) = (7 + f x*r y)/8 := by
  have he (z : Word 3) : mix f (x,z) * mix r (y,z) =
      1 + if z = 0 then f x*r y-1 else 0 := by
    by_cases h : z=0 <;> simp [mix,branch,h]
  simp only [he,avg,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.sum_ite_eq',
    card_word]
  push_cast
  ring

omit [Fintype A] in
theorem Diag.controlled {f : A → ℂ} (h : Diag f g d) :
    Diag (fun z : A × Bool => if z.2 then f z.1 else 1)
      (6815*(Circuit.width A+g+1)+76*g)
      (1800*(Nat.clog 2 (Circuit.width A+g)+1)+75*d) := by
  unfold Diag at *
  convert (block_control h).view (Wiring.comm A Bool) using 1
  ext ⟨x,u⟩ ⟨y,v⟩
  cases u <;> cases v <;> simp [ctrl,branches_apply,diagonal_apply,Matrix.one_apply]

def mixG (k n g : ℕ) := 145*k+(6815*(n+g+1)+76*g)
def mixD (k n g d : ℕ) := 64*k+72+(1800*(Nat.clog 2 (n+g)+1)+75*d)

theorem Diag.mixed {f : A → ℂ} (h : Diag f g d)
    (hc : Computes branch k k) :
    Diag (mix f) (mixG k (Circuit.width A) g) (mixD k (Circuit.width A) g d) := by
  have hm := (h.controlled.onFirst (Word 3)).view (Wiring.swapLast A (Word 3) Bool)
  have he := (hc.onSecond A).pull (show Builds (diagonal _) _ _ from hm)
  unfold Diag mixG mixD
  convert he using 1
  ext ⟨x,u⟩ ⟨y,v⟩
  by_cases hx : x=y <;> by_cases hu : u=v <;>
    simp [mix,hx,hu]

def paired (f : A × B → ℂ) (z : A × B × Word 3) := mix f ((z.1,z.2.1),z.2.2)

theorem Diag.paired_test {f : A × B → ℂ} (h : Diag f g d) (hc : Computes branch k k) :
    Diag (paired f) (mixG k (Circuit.width (A × B)) g)
      (mixD k (Circuit.width (A × B)) g d) :=
  (h.mixed hc).view (Wiring.assoc A B (Word 3)).symm

omit [Fintype A] [Reg A] [DecidableEq A] [DecidableEq B] in
theorem paired_avg (f r : A × B → ℂ) (x y : A) :
    avg (fun z => paired f (x,z) * paired r (y,z)) =
      (7 + avg (fun z => f (x,z)*r (y,z)))/8 := by
  haveI : Nonempty B := ⟨zeros B⟩
  rw [avg_pairs]
  simp only [paired,mix_avg]
  have hb : (Fintype.card B:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp

end HexagonV2.Mean
