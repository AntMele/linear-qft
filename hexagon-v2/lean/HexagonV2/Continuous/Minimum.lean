import HexagonV2.Continuous.Circuit

/-!
# Lower bounds in the continuous alphabet

Counting only gates on pairs of wires makes all single-qubit gates
free. The input and output are the first w wires, and only the channel
on these wires is tested. For n at least 50 the additive lower bounds
imply linear size and logarithmic depth with absolute constants.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

variable {v : Circuit w}

/-- Each minimum ranges over all auxiliary widths and all local unitaries. -/
def least (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) (cost : Circuit w → ℕ) :=
  sInf {j : ℕ | ∃ u : Circuit w, cost u = j ∧ u.Approximates e V ε}

def pairMinimum (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) :=
  least e V ε Circuit.pairs

def gateMinimum (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) :=
  least e V ε (fun v => v.gates.length)

def depthMinimum (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) :=
  least e V ε (fun v => v.layers.length)

theorem least_attained (h : v.Approximates e V ε) (cost : Circuit w → ℕ) :
    ∃ u : Circuit w, cost u = least e V ε cost ∧ u.Approximates e V ε := by
  let s := {j : ℕ | ∃ u : Circuit w, cost u = j ∧ u.Approximates e V ε}
  exact Nat.sInf_mem (s:=s) ⟨cost v,v,rfl,h⟩

theorem least_le (h : v.Approximates e V ε) (cost : Circuit w → ℕ) :
    least e V ε cost ≤ cost v := by
  unfold least
  exact Nat.sInf_le ⟨v,rfl,h⟩

/-- The additive light-cone estimates before passing to constant factors. -/
theorem arbitrary (T : Target n V) (he : ε < 1) (h : v.Approximates e V ε) :
    n/2 ≤ 12 * 2^v.layers.length ∧ n/2 ≤ 12 + v.pairs :=
  continuous_lower e v.layers v.legal T he h

theorem lower (T : Target n V) (hn : 50 ≤ n) (he : ε < 1) (h : v.Approximates e V ε) :
    n ≤ 4*v.pairs ∧ Real.logb 2 (n:ℝ) ≤ 6*(v.layers.length:ℝ) := by
  obtain ⟨hd,hp⟩ := arbitrary T he h
  have ht : 1 ≤ v.layers.length := by
    by_contra! hh
    rw [show v.layers.length=0 by omega,pow_zero] at hd
    omega
  have hv : n ≤ 2^(v.layers.length+5) := by
    rw [pow_add]
    have := Nat.one_le_pow v.layers.length 2 (by decide)
    norm_num
    omega
  have hb : (1:ℝ) < 2 := by norm_num
  have hh := Real.logb_le_logb_of_le hb (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ 2^(v.layers.length+5) by exact_mod_cast hv)
  rw [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hh
  exact ⟨by omega,hh.trans (by exact_mod_cast show v.layers.length+5 ≤ 6*v.layers.length by omega)⟩

theorem minima (T : Target n V) (hn : 50 ≤ n) (he : ε < 1) (h : v.Approximates e V ε) :
    n ≤ 4*pairMinimum e V ε ∧ pairMinimum e V ε ≤ gateMinimum e V ε ∧
      Real.logb 2 (n:ℝ) ≤ 6*(depthMinimum e V ε:ℝ) := by
  obtain ⟨p,hp,ha⟩ := least_attained h Circuit.pairs
  obtain ⟨g,hg,hb⟩ := least_attained h (fun u => u.gates.length)
  obtain ⟨d,hd,hc⟩ := least_attained h (fun u => u.layers.length)
  change p.pairs = pairMinimum e V ε at hp
  change g.gates.length = gateMinimum e V ε at hg
  change d.layers.length = depthMinimum e V ε at hd
  rw [← hp, ← hg, ← hd]
  refine ⟨(lower T hn he ha).1,?_,(lower T hn he hc).2⟩
  rw [hp]
  exact (least_le hb Circuit.pairs).trans g.pairs_le

end HexagonV2.Continuous
