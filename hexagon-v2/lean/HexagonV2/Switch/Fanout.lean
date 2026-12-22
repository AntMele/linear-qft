import HexagonV2.Switch.Layout

/-!
# A binary tree of CNOTs for the common control
-/

noncomputable section
namespace HexagonV2.Switch
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Schedule
open scoped Matrix.Norms.L2Operator
variable {A B C I : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] {c n N a d g k q : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def doubled (n : ℕ) : State n × State n ≃ State (n+n) where
  toFun x i := Sum.elim x.1 x.2 (finSumFinEquiv.symm i)
  invFun x := (fun i => x (finSumFinEquiv (.inl i)),fun i => x (finSumFinEquiv (.inr i)))
  left_inv x := by simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Prod.mk.eta]
  right_inv x := by
    funext j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem doubled_wire (n : ℕ) : Wiring (doubled n) := by
  rintro ⟨i,u⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    refine ⟨Sum.inl (i,u),fun x => ?_⟩
    change doubled n x _ = x.1 i
    simp only [doubled,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inl]
  | inr i =>
    refine ⟨Sum.inr (i,u),fun x => ?_⟩
    change doubled n x _ = x.2 i
    simp only [doubled,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inr]

theorem double_control (n : ℕ) (b : Bool) :
    doubled n (copies n b,copies n b) = copies (n+n) b := by
  funext i
  change Sum.elim _ _ (finSumFinEquiv.symm i) = b
  cases finSumFinEquiv.symm i <;> rfl

theorem copy_tree (k : ℕ) :
    Computes (copies (2^k)) (18*2^k) (18*(k+1)) := by
  induction k with
  | zero =>
    have w : Wiring (Equiv.funUnique (Fin 1) Bool).symm := by
      exact fun _ => ⟨(),fun _ => rfl⟩
    exact ((Computes.copy Bool).output w).mono (by simp) (by omega)
  | succ k ih =>
    rw [pow_succ,mul_two]
    have hc := Computes.copy (State (2^k))
    have h := ih.seq ((hc.fork hc).output (doubled_wire _))
    apply (h.change (double_control _)).mono
    · simp only [State,width_array,width_bool,Fintype.card_fin]; omega
    · omega

theorem fanout (n : ℕ) :
    Computes (copies n) (46*(n+1)) (27*(Nat.clog 2 n+1)) := by
  let f := Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) n)
  have he := (Arithmetic.round_length n).1
  exact ((copy_tree (Nat.clog 2 n)).seq (Scan.take_cost Bool f.injective)).mono
    (by rw [width_bool,Fintype.card_fin,mul_one]; omega) (by omega)

end HexagonV2.Switch
