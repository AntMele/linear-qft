import UnitaryQFT.Encoding.SelectorAverage
import UnitaryQFT.Encoding.ExpandCircuit
import UnitaryQFT.Synthesis.Program

/-! Explicit bounds on both seed length and cost of selecting a term.
The counting circuit needs logarithmic-width registers. Its cost is
linear in the total bit length whenever the words cover those indices. -/

noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Batch Encoding.Sparse
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {α η : ℝ} {C d p k L s i g l r n : ℕ}

def controlBound (C d : ℕ) :=
  200000*(d+1)*(C+1)*(5*(C+1)+1)

def samplerBound (C d L : ℕ) :=
  2*controlBound C d + 2*L + 20*capacity C d + 20000

theorem family_linear (hi : i ≤ 2^p) (hs : p+1 ≤ s) :
    familyCost C d i ≤ controlBound C d*i*s := by
  let a := 5*(C+1)
  have hc : countWidth (a*i) ≤ a+p := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    rw [pow_add]
    have hb : a+1 ≤ 2^a := Nat.lt_two_pow_self
    have hu := Nat.mul_le_mul_right (2^p) hb
    rw [add_mul,one_mul] at hu
    have hn : 0 < 2^p := by positivity
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left a hi) hn) hu
  have hw : countWidth (a*i) + 1 ≤ (a+1)*s := by
    rw [add_mul,one_mul]
    have := Nat.le_mul_of_pos_right a (show 0 < s by omega)
    omega
  unfold familyCost controlBound
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  unfold a
  exact le_of_eq (by ring)

variable {J O K : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K]

theorem sparse_storage (hj : Fintype.card J ≤ n) (ho : Fintype.card O ≤ n)
    (hu : Fintype.card K ≤ n) (hn : 1 ≤ n) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : k ≤ n) :
    sparseBits J O K s k (Fintype.card J) ≤ 20*n*s ∧
    width (Payload J O K s) ≤ 3*n*s := by
  have ha : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  let m := ceilGroups (Sparse.length J J K) k
  have hb : k*m ≤ 5*n := by
    rw [mul_comm]
    refine (Nat.div_mul_le_self _ _).trans ?_
    unfold Sparse.length
    omega
  have hc := Nat.le_mul_of_pos_left m hk
  have he := Nat.le_mul_of_pos_left s hn
  have hf := Nat.le_mul_of_pos_right n hs
  have hg := Nat.mul_le_mul_right s hj
  have hh := Nat.mul_le_mul_right s hu
  unfold m at hb hc
  unfold sparseBits Sparse.budget rawBits
  rw [add_mul,one_mul,mul_comm s (Fintype.card J),mul_comm s (Fintype.card K)]
  simp only [Payload, V, width_prod, width_word, width_array, width_bool, mul_one, mul_assoc]
  omega

variable {I R : Type} [Fintype I] [Nonempty I] [Fintype R] [DecidableEq R] [Nonempty R]
  {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ} {A : Matrix O (Encoding.Group R) ℤ}

private theorem cost_le {m w h u a L : ℕ} (hm : m ≤ 20*(a*i)*s)
    (hy : w ≤ 3*(a*i)*s) (ha : h ≤ u*i*s)
    (hl : l ≤ L*i*s) (hf : r ≤ L*i*s) (hpos : 1 ≤ i*s) :
    m ≤ (2*u+2*L+20*a+20000)*i*s ∧
    max (w+h+l) (2*(h+r)+20000) ≤ (2*u+2*L+20*a+20000)*i*s := by
  simp only [add_mul, mul_assoc] at hm hy ha hl hf ⊢
  omega

theorem sampler_cost (hc : CodesFor α η C d k G H E A)
    (hi : Fintype.card I ≤ 2^p) (hs : p+1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I)
    (hl : l ≤ L*Fintype.card I*s) (hf : r ≤ L*Fintype.card I*s) :
    let b := samplerBound C d L * Fintype.card I * s
    let Y := Payload (Groups R) (ThreeRows O) K s
    sparseBits (Groups R) (ThreeRows O) K s k (Fintype.card (Groups R)) ≤ b ∧
    drawCost Y (familyCost C d (Fintype.card I)) l r ≤ b := by
  intro b Y
  obtain ⟨hb,ho,_⟩ := capacities hc
  have hn := hc.1.input_size.trans hb
  have hk := hc.2.2.2.2.2.2.2.1
  have hk' : k ≤ Fintype.card I :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 3*s)).trans hr
  have hw : 1 ≤ Fintype.card I := Fintype.card_pos
  have hpos : 1 ≤ Fintype.card I*s := hw.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨hm,hy⟩ := sparse_storage (hc.1.groups_size.trans hb) ho (hc.1.extra_size.trans hb)
    (hw.trans hn) (by omega : 1 ≤ s) hk (hk'.trans hn)
  have ha := family_linear (C:=C) (d:=d) hi hs
  exact cost_le hm hy ha hl hf hpos

end UnitaryQFT.Dyadic
