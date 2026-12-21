import UnitaryQFT.Encoding.CompareCounts
import UnitaryQFT.Encoding.GroupBitsWeight

/-! Population count by a balanced tree. A node with 2^j input bits
uses a (j+1)-bit word. Widening the two child results costs no gates. -/
noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset

namespace Population

def cost : ℕ → ℕ
  | 0 => 0
  | d+1 => cost d + cost d + addBudget (d+2)

theorem bound (d : ℕ) : cost d + 200*(d+3) ≤ 600*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [cost,pow_succ]
    unfold addBudget
    omega

def count {I : Type} [Fintype I] (x : I → Bool) : ℕ :=
  ∑ i, if x i then (1:ℕ) else 0

def output (d : ℕ) (x : Fin (2^d) → Bool) : Word (d+1) := ↑(count x)

theorem exact_count (d : ℕ) (x : Fin (2^d) → Bool) : (output d x).val = count x := by
  have hc : count x ≤ 2^d := by
    apply le_trans (sum_le_sum (g:=fun _ => 1) (fun _ _ => by split <;> simp))
    simp
  rw [output,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_succ]
  have := Nat.two_pow_pos d
  omega

theorem balanced (d : ℕ) : Computes (output d) (cost d) := by
  induction d with
  | zero =>
    apply Computes.proj
    intro i
    change Fin 1 at i
    refine .inr ⟨((0:Fin 1),()),fun x => ?_⟩
    change bit (output 0 x) i.val = x 0
    rw [show i = 0 from Subsingleton.elim _ _]
    have he : count x = if x 0 then 1 else 0 := by
      change (∑ i : Fin 1, if x i then (1:ℕ) else 0) = _
      rw [Fin.sum_univ_one]
    rw [output,he]
    cases x 0 <;> decide
  | succ d ih =>
    let e : Bool × Fin (2^d) ≃ Fin (2^(d+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    let half (b : Bool) (x : Fin (2^(d+1)) → Bool) (i : Fin (2^d)) := x (e (b,i))
    have hw (b : Bool) : Projection (half b) :=
      fun j => .inr ⟨(e (b,j.1),j.2),fun _ => rfl⟩
    have hc (b : Bool) := (ih.pre (hw b)).map (Projection.widen (d+1) (d+2))
    rw [cost]
    convert (hc true).plusWords (hc false) using 1
    funext x
    rw [exact_count,exact_count,← Nat.cast_add]
    have he : count x = count (half true x)+count (half false x) := by
      unfold count
      rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
    rw [output,he]

theorem padded (I : Type) [Fintype I] [DecidableEq I] {d : ℕ}
    (h : Fintype.card I ≤ 2^d) :
    Computes (fun x : I → Bool => (count x : Word (d+1))) (cost d) := by
  let e : Fin (2^d) ≃ I ⊕ Fin (2^d - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp;omega)
  let pad (x : I → Bool) (i : Fin (2^d)) := Sum.elim x (fun _ => false) (e i)
  have hw : Projection pad := by
    rintro ⟨i,u⟩
    cases he : e i with
    | inl j => exact .inr ⟨(j,u),fun _ => by simp [pad,he]⟩
    | inr j => exact .inl ⟨false,fun _ => by simp [pad,he]⟩
  convert (balanced d).pre hw using 1
  funext x
  have he : count (pad x) = count x := by
    unfold count
    rw [← Equiv.sum_comp e.symm,Fintype.sum_sum_type]
    simp [pad]
  rw [output,he]

end Population

/-- Linear gate and scratch budgets for the exact Hamming weight,
including uncomputation, also when the input index type is empty. -/
theorem population (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ℕ, d ≤ 2*Fintype.card I+2 ∧ Fintype.card I < 2^d ∧
      Computes (fun x : I → Bool =>
        ((∑ i, if x i then (1:ℕ) else 0 : ℕ) : Word d)) (10000*(Fintype.card I+1)) := by
  obtain ⟨hl,hu,hw⟩ := width_count (Fintype.card I)
  have hc := Population.bound (countWidth (Fintype.card I))
  refine ⟨countWidth (Fintype.card I)+1,by omega,?_,(Population.padded I hu.le).mono (by omega)⟩
  rw [pow_succ]
  omega

end UnitaryQFT.Encoding
