import UnitaryQFT.Bounds.Parameters
import UnitaryQFT.Circuit.Padding

/-! Section V. The short-transform construction of Lemma III.2 is an
explicit hypothesis. Everything after this interface, including routing
and discarding the shared work register, is proved here. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit LinearQFT.Blocks
open scoped Matrix.Norms.L2Operator

/-- The gate and joint-error part of Lemma III.2. K absorbs the threshold
and the inverse exponential rate. The same constant G bounds the width of
the work register, clean scratch space and gate count per input qubit. -/
def ShortAt (P k G : ℕ) : Prop :=
  ∃ w ≤ G * P, Realized (qft P) (0 : Word w) (G * P) (G * P) (1 / 2^k)

def Short (K G : ℕ) : Prop :=
  ∀ P k : ℕ, (∃ r : ℕ, P = 2^r) → K * (k+1) ≤ P → ShortAt P k G

variable {n m b L K G w : ℕ} {ε d : ℝ}

/-- Assemble a circuit with a fixed set of work qubits. Every leaf
uses the same short transform, padded to the requested width. -/
theorem assemble {a : ℕ} (s : Layout b n L) (hd : 0 ≤ d)
    (h : Realized (qft (2*b)) (0 : Word w) (G * (2*b)) a d) :
    Realized (qft n) ((0 : Word (2*b)),(0 : Word w))
      (calls L * (2*b + G * (2*b))) a (calls L * d + truncError b L) := by
  let E := Word (2*b) × Word w
  let z : E := (0,0)
  have he (i : ℕ) : ∃ U : Sq (Word i × E), i ≤ 2*b →
      Routed U (2*b + G*(2*b)) a ∧ Near (U * init (Word i) z) (init (Word i) z * qft i) d := by
    by_cases hi : i ≤ 2*b
    · obtain ⟨U,hu⟩ := padded h hd hi
      exact ⟨U,fun _ => hu⟩
    · exact ⟨1,fun hl => False.elim (hi hl)⟩
  choose f hf using he
  obtain ⟨W,plan⟩ := overlapping s f
  have hc := plan.cost (fun i hi => (hf i hi).1)
  have hs := plan.sound (z := z) hd (fun i hi => ⟨(hf i hi).1.iso,(hf i hi).2⟩)
  exact ⟨W,hc,chain hs.2.2 (post (init_iso z) s.error)⟩

def gateFactor (K G : ℕ) := 3 + 4*(G+1)*(4+20*K)
def workFactor (K G : ℕ) := (G+1)*(20*K)

theorem resources (s : Layout b n L) (hb : b ≤ 2*(5*K) * bits n m) (hw : w ≤ G * (2*b)) :
    2*b + w ≤ workFactor K G * bits n m ∧
    3 * (n + (2*b + w)) + calls L * (2*b + G * (2*b)) ≤ gateFactor K G * (n+m) := by
  have hb' : 2*b ≤ 20*K * bits n m := by linarith
  have ha : 2*b + w ≤ workFactor K G * bits n m := by
    unfold workFactor
    rw [mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left (G+1) hb')
    rw [add_mul, one_mul]
    omega
  have hnm : bits n m ≤ n+m := by rw [Nat.add_comm n]; exact (bit_range s.dimensions.2.1 m).2
  have hq : calls L * (2*b) ≤ (4+20*K) * (n+m) := by
    have := (call_bound s).2
    have hnb := hb'.trans (Nat.mul_le_mul_left (20*K) hnm)
    rw [add_mul]
    omega
  have hw' : 2*b + w ≤ (G+1)*((4+20*K)*(n+m)) := by
    refine ha.trans ?_
    unfold workFactor
    rw [mul_assoc]
    gcongr
    omega
  have hq' := Nat.mul_le_mul_left (G+1) hq
  rw [show calls L * (2*b + G * (2*b)) = (G+1) * (calls L * (2*b)) by ring]
  unfold gateFactor
  constructor
  · exact ha
  · linarith

/-- The gate count refers to the full implementation, including the final
permutation. The diamond distance uses arbitrary finite reference systems. -/
def Target (n m K G : ℕ) (ε : ℝ) : Prop :=
  ∃ (P w : ℕ) (W : Sq (Word n × (Word P × Word w))),
    P + w ≤ workFactor K G * bits n m ∧
    Gates 3 W (gateFactor K G * (n+m)) (workFactor K G * bits n m) ∧
    Compiler.Discrete W (9 * (gateFactor K G * (n+m))) ∧
    ‖W * init (Word n) ((0 : Word P),(0 : Word w)) -
      init (Word n) ((0 : Word P),(0 : Word w)) * qft n‖ ≤ ε/2 ∧
    Process.diamond (reduced W (0,0)) (fourierChannel n) ≤ ε

/-- For a fixed size and precision we only need one short circuit. -/
theorem reduction_at (hs : ∀ P k : ℕ, (∃ r : ℕ, P = 2^r) → K * (k+1) ≤ P →
    P ≤ 20 * K * bits n m → ShortAt P k G) (hk : 0 < K) (hn : 0 < n)
    (hm : 1 / (2:ℝ)^m ≤ ε) : Target n m K G ε := by
  let b := blockSize (5*K) n m
  have ht := (bit_range hn m).1
  obtain ⟨hl,hu⟩ := block_range (C := 5*K) (by omega) hn m
  change 5*K * bits n m ≤ b at hl
  have hg := Nat.mul_le_mul_right (bits n m) (show 5 ≤ 5*K by omega)
  have hc : bits n m + 4 ≤ b := by omega
  have hp : ∃ r : ℕ, 2*b = 2^r := by
    refine ⟨Nat.clog 2 (5*K * bits n m) + 1, ?_⟩
    rw [pow_succ, Nat.mul_comm]
    rfl
  have hsize : K * (bits n m + 4 + 1) ≤ 2*b := by
    have := Nat.mul_le_mul_left K (show bits n m + 4 + 1 ≤ 10*bits n m by omega)
    linarith
  obtain ⟨w,hw,h⟩ := hs (2*b) (bits n m + 4) hp hsize (by linarith)
  obtain ⟨L,⟨s⟩⟩ := layout_exists (b := b) (by omega) hn
  obtain ⟨W,hW,he⟩ := assemble s (tolerance_pos n m).le h
  obtain ⟨ha,hg'⟩ := resources s hu hw
  have cost : Gates 3 W (gateFactor K G * (n+m)) (workFactor K G * bits n m) :=
    hW.gates.mono (by simpa only [width_prod, width_word] using hg') (by
      have hh := (resources (G := G) (w := G*(2*b)) s hu le_rfl).1
      omega)
  have hd : 0 ≤ ε/2 := by have : 0 < ε := lt_of_lt_of_le (by positivity) hm; positivity
  have hj := he.mono (error_budget s hc hm)
  refine ⟨2*b,w,W,ha,cost,Compiler.of_gates cost,(operator_error_iff _ _ hd).mp hj,?_⟩
  exact (joint_diamond cost.iso (qft_iso n) hd hj).trans (by linarith)

theorem reduction (hs : Short K G) (hk : 0 < K) (hn : 0 < n)
    (hm : 1 / (2:ℝ)^m ≤ ε) : Target n m K G ε :=
  reduction_at (fun P k hp hsize _ => hs P k hp hsize) hk hn hm

def precision (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊

theorem precision_spec (hε : 0 < ε) : 1 / (2:ℝ)^precision ε ≤ ε := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by positivity : 0 < 1 / ε)).mp (Nat.le_ceil (Real.logb 2 (1/ε)))
  rw [Real.rpow_natCast, div_le_iff₀ hε, mul_comm] at h
  exact (div_le_iff₀ (by positivity)).mpr h

/-- Conditional reduction from the short-transform lemma to the general
error and size bounds. No claim about classical generation time is assumed
or concluded here. -/
theorem arbitrary_accuracy (hs : Short K G) (hk : 0 < K) (hn : 0 < n)
    (hε : 0 < ε) : Target n (precision ε) K G ε :=
  reduction hs hk hn (precision_spec hε)

theorem exponential_accuracy (hs : Short K G) (hk : 0 < K) (hn : 0 < n) :
    Target n n K G (1 / (2:ℝ)^n) := reduction hs hk hn le_rfl

end UnitaryQFT
