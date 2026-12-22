import UnitaryQFT.TCount.Readout
import UnitaryQFT.Circuit.Alphabet
import UnitaryQFT.Circuit.Controlled

/-! Connect the charged-gate model of Theorem I.1 to the path model
of Theorem I.2, including every use of a clean workspace. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open LinearQFT.Circuit LinearQFT.Compiler

private theorem H_action (i : Axis) :
    hadamardᴴ * sigma i * hadamard =
      if i.1 && i.2 then -sigma i.swap else sigma i.swap := by
  rcases i with ⟨a,b⟩
  ext x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [sigma,LinearQFT.hadamard,Matrix.mul_apply,add_mul,mul_assoc,sc_mul]
  all_goals ring_nf
  all_goals norm_num [sc_sq]
  all_goals ring

theorem H_free : Run (regs Bool) (regs Bool) 0 hadamard := by
  apply Run.clifford
  intro j
  rw [reg_bit]
  change Frame.Signed _ (hadamardᴴ * sigma (j ()) * hadamard)
  rw [H_action]
  right
  refine ⟨(fun _ => (j ()).swap),?_⟩
  rw [reg_bit]; split <;> first | exact Or.inl rfl | exact Or.inr rfl

set_option maxHeartbeats 800000 in
private theorem cx_sign (a b c d x y r s : Bool) :
    sigma (a,b) x r * sigma (c,d) (y ^^ x) (s ^^ r) =
      (if a && d && (b == c) then -1 else 1) *
        (sigma (a,b ^^ d) x r * sigma (c ^^ a,d) y s) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases x <;> cases y <;> cases r <;> cases s <;>
    simp [sigma,Complex.I_mul_I]

private theorem cx_free_pair :
    (bitFrame.pair bitFrame).Clifford (bitFrame.pair bitFrame) (perm cx) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  right
  refine ⟨((a,b ^^ d),(c ^^ a,d)),?_⟩
  have he (x y r s : Bool) :
      (((perm cx)ᴴ * (bitFrame.pair bitFrame).op ((a,b),(c,d)) * perm cx)
        (x,y) (r,s)) = (if a && d && (b == c) then -1 else 1) *
        (bitFrame.pair bitFrame).op ((a,b ^^ d),(c ^^ a,d)) (x,y) (r,s) := by
    rw [perm_pull]; exact cx_sign a b c d x y r s
  cases h : (a && d && (b == c))
  · left; ext ⟨x,y⟩ ⟨r,s⟩; rw [he,h]; simp
  · right; ext ⟨x,y⟩ ⟨r,s⟩; rw [he,h]; simp

theorem cx_free : Run (regs (Bool × Bool)) (regs (Bool × Bool)) 0 (perm cx) := by
  apply (Run.clifford cx_free_pair).rename
  · rintro ⟨i,j⟩
    refine ⟨Sum.elim (fun _ => i) (fun _ => j),?_⟩
    rw [← pair_regs (A:=Bool) (B:=Bool) ((fun _ => i),(fun _ => j))]
    ext ⟨x,y⟩ ⟨r,s⟩; rw [Frame.pair_apply,Frame.pair_apply,reg_bit,reg_bit]
  · intro j
    obtain ⟨⟨i,l⟩,h⟩ := unpair_regs Bool Bool j
    refine ⟨(i (),l ()),?_⟩
    rw [h]; ext ⟨x,y⟩ ⟨r,s⟩; rw [Frame.pair_apply,Frame.pair_apply,reg_bit,reg_bit]

theorem T_angle : χ (1 : Word 3) = phase := by
  rw [eighth_phase,phase,sc]
  norm_num [Precision.rt,Precision.t]
  ring

theorem T_paid : Run (regs Bool) (regs Bool) 1 T := by
  let V : Op Bool (Bool × Bool) := Matrix.of fun z y => if z=(y,y) then 1 else 0
  have hv : bitFrame.Clifford (bitFrame.pair bitFrame) V := by
    rintro ⟨i,j⟩
    have he (x y : Bool) : (Vᴴ * (bitFrame.pair bitFrame).op (i,j) * V) x y =
        sigma i x y * sigma j x y := by
      simp [V,Matrix.mul_apply]
      rfl
    rcases copied_pauli i j with h|⟨l,h|h⟩
    · left; ext x y; rw [he,h]; rfl
    · right; refine ⟨l,Or.inl ?_⟩
      ext x y; rw [he,h]; rfl
    · right; refine ⟨l,Or.inr ?_⟩
      ext x y; rw [he,h]; rfl
  have hr : Run bitFrame bitFrame 1 T := by
    apply Run.paid hv
    intro v; funext i; cases i <;>
      simp [T,rotation,foldBit,V,mulVec,dotProduct,diagonal_apply,T_angle]
  exact hr.rename single_bit (fun j => ⟨_,reg_bit j⟩)

/-- The inverse phase costs one T gate, since T† = S† T. -/
theorem Tdag_paid : Run (regs Bool) (regs Bool) 1 Tᴴ := by
  let V : Sq Bool := Matrix.diagonal fun a => if a then -Complex.I else 1
  have hv : bitFrame.Clifford bitFrame V := by
    rintro ⟨i,j⟩
    right
    refine ⟨(i,j ^^ i),?_⟩
    change Vᴴ * sigma (i,j) * V = sigma (i,j ^^ i) ∨
      Vᴴ * sigma (i,j) * V = -sigma (i,j ^^ i)
    cases i <;> cases j <;>
      solve | (left; ext a b; cases a <;> cases b <;>
                  simp [V,sigma,Matrix.mul_apply,diagonal_apply,Complex.I_mul_I])
            | (right; ext a b; cases a <;> cases b <;>
                  simp [V,sigma,Matrix.mul_apply,diagonal_apply,Complex.I_mul_I])
  have he : Tᴴ = V * T := by
    have ep : conj phase = -Complex.I * phase := by
      have hc : conj Precision.rt = Precision.rt := Complex.conj_ofReal _
      simp only [phase,map_div₀,map_add,map_one,Complex.conj_I,hc,← mul_div_assoc]
      congr 1
      linear_combination Complex.I_sq
    ext a b
    cases a <;> cases b <;> simp [T,rotation,Matrix.mul_apply,V,diagonal_apply,T_angle,ep]
  rw [he]
  exact T_paid.seq ((Run.clifford hv).rename single_bit (fun j => ⟨_,reg_bit j⟩))

theorem discrete_run {A : Type} [Fintype A] [DecidableEq A] [Reg A]
    {U : Sq A} {g : ℕ} (h : Discrete U g) :
    ∃ k ≤ g, Run (regs A) (regs A) k U := by
  induction h with
  | skip => exact ⟨0,le_rfl,run_id _⟩
  | had => exact ⟨0,by decide,H_free⟩
  | piOverFour => exact ⟨1,le_rfl,T_paid⟩
  | cnot => exact ⟨0,by decide,cx_free⟩
  | mul _ _ ih ih' =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨l,hl,g⟩ := ih'
    exact ⟨l+k,by omega,g.seq h⟩
  | left _ B ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨k,hk,regs_lift h B⟩
  | view _ he ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨k,hk,adj_view h he⟩
  | clean _ he ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨k,by omega,clean h he⟩
  | mono _ hg ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨k,hk.trans hg,h⟩
