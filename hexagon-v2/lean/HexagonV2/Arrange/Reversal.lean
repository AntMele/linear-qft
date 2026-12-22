import HexagonV2.Arrange.Reverse

/-!
# Output wiring before the signed carry is added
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


theorem number (M n t : ℕ) (hM : 0 < M) (ht : t < M^n) :
    (∑ i : Fin n, (t / M^i.val % M) * M^i.val) = t := by
  induction n generalizing t with
  | zero => simp at ht; simp [show t = 0 by omega]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (t/M) ((Nat.div_lt_iff_lt_mul hM).mpr (by rwa [← pow_succ]))
    simp only [Fin.val_zero,pow_zero,Nat.div_one,mul_one,Fin.val_succ]
    conv => rhs; rw [← Nat.mod_add_div t M,← h]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul,pow_succ']
    ring

theorem packed_eq (x : Row q n) :
    (digits (2^q) n).symm x = ↑(∑ i, (x i).val * (2^q)^i.val) := by
  obtain ⟨y,rfl⟩ := (digits (2^q) n).surjective x
  rw [Equiv.symm_apply_apply]
  change y = ↑(∑ i, (digit y i).val * (2^q)^i.val)
  simp only [digit_val,number (2^q) n y.val (by positivity) (ZMod.val_lt y),
    ZMod.natCast_zmod_val]

def backwards (q n : ℕ) : Row q n ≃ Wide q n :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans (digits (2^q) n).symm

theorem backwards_eq (x : Row q n) : backwards q n x = ↑(reverseValue x) := by
  change (digits (2^q) n).symm (fun i => x i.rev) = _
  rw [packed_eq,reverseValue,← Equiv.sum_comp Fin.revPerm fun i : Fin n => (x i.rev).val * (2^q)^i.val]
  apply congrArg Nat.cast
  refine sum_congr rfl fun i _ => ?_
  change (x i.rev.rev).val * (2^q)^i.rev.val = _
  rw [Fin.rev_rev,Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega]

theorem back_layout (q n : ℕ) : Wiring (backwards q n) := by
  apply Wiring.trans _ (digits_layout q n).symm
  rintro ⟨i,u⟩
  exact ⟨(i.rev,u),fun _ => rfl⟩

def apart (q g : ℕ) : Out q g ≃ Two q g where
  toFun z := (Overlap.low z,Overlap.high z)
  invFun x := (fun i => pair (x.2 i) (x.1 i.succ),x.1 0)
  left_inv z := by
    refine Prod.ext (funext fun i => ?_) (by simp [Overlap.low])
    simp only [Overlap.low,Overlap.high,Fin.cons_succ]
    exact (Overlap.join _).apply_symm_apply _
  right_inv x := by
    refine Prod.ext (funext ?_) (funext fun i => ?_)
    · refine Fin.cases (by simp [Overlap.low]) (fun i => ?_)
      simp only [Overlap.low,Fin.cons_succ]
      exact congrArg Prod.snd ((Overlap.join _).symm_apply_apply (x.2 i,x.1 i.succ))
    · exact congrArg Prod.fst ((Overlap.join _).symm_apply_apply (x.2 i,x.1 i.succ))

theorem apart_layout (q g : ℕ) : Wiring (apart q g) := by
  suffices Wiring (apart q g).symm from this.symm
  rintro (⟨i,u⟩|u)
  · obtain ⟨j,hj⟩ := join_layout q u
    rcases j with j|j
    · exact ⟨Sum.inr (i,j),fun x => hj (x.2 i,x.1 i.succ)⟩
    · exact ⟨Sum.inl (i.succ,j),fun x => hj (x.2 i,x.1 i.succ)⟩
  · exact ⟨Sum.inl (0,u),fun _ => rfl⟩

def back (q g : ℕ) : Out q g ≃ In q g :=
  (apart q g).trans ((backwards q (g+1)).prodCongr (Equiv.refl _))

theorem back_wire (q g : ℕ) : Wiring (back q g) :=
  (apart_layout q g).trans ((back_layout _ _).prod (Wiring.refl _))

end HexagonV2.Arrange
