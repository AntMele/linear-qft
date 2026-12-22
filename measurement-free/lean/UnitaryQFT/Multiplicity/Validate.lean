import UnitaryQFT.Multiplicity.Corners
import UnitaryQFT.Multiplicity.Entries

/-! Test the proposed list of multiplicities by checking its shape, total and corners. Only the shorter list of group counts is sorted. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


def valid (h : g = 2^d) (q : ℕ) (z : Pair g K p) :=
  falling z.2 && decide (degree z.1 = degree z.2) && check q (down h z.1,z.2)

theorem valid_iff (h : g = 2^d) (hK : K ≤ 2^q) {z : Pair g K p} (hz : degree z.1 ≤ K) :
    valid h q z = true ↔ ∀ j, values z.2 j = height (values z.1) j.val := by
  obtain ⟨hp,ha⟩ := ranked h z.1
  have he : degree (down h z.1) = degree z.1 := by
    obtain ⟨e,he⟩ := hp
    exact Fintype.sum_equiv e _ _ he
  have hk := he.le.trans hz
  have ht := unique (y:=values z.2) ha (show ∑ i, values (down h z.1) i ≤ K from hk)
  rw [height_perm hp] at ht
  change _ ∧ degree z.2 = degree (down h z.1) ∧ _ ↔ _ at ht
  rw [he] at ht
  rw [←ht,valid,Bool.and_eq_true,Bool.and_eq_true,falling_iff,decide_eq_true_eq,
    check_iff _ hk hK, and_assoc,eq_comm (a:=degree z.1)]

def cost (c : Compact.Machine) (g K p d q : ℕ) :=
  7*(K*p)+70000*(K+1)*(p+1) + balanceCost g K p + 39 +
  (g*p+K*p+(7*(g*p)+sorting d g p+6*(K*p))+priceCheck c g K p q) + 39

def verify (h : g = 2^d) (hg : g ≤ 2^p) (hk : K ≤ 2^p)
    (ht : Select.allowance c*(g+1)*(q+2)^5 ≤ 2^q) :
    Code (valid (p:=p) (K:=K) h q) (cost c g K p d q) := by
  let z := Wires.root (Pair g K p)
  let a := z.snd.project (arr (wordOrder p) K) (fallingCode K p)
  let b := balanceCode hg hk
  let f := z.fst.project (arr (wordOrder p) g) (downCode h p)
  let t := (f.both (z.snd.read (arr (wordOrder p) K))).thenDo
    (joinOrder (arr (wordOrder p) g) (arr (wordOrder p) K)) (checkCode ht)
  exact (a.meet b).meet t

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
