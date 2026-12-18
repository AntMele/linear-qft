import LinearQFT.Compiler.Attempt

/-! Repeat up to a fixed cutoff. On exhaustion the circuit outputs the zero state. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

variable {v : Ket (B × C)} {y : Ket B} {z : C} {P : Process A (A × B)}

def afterTrial (z : C) (P : Process A (A × B)) (i : C) : Process (A × B) (A × B) :=
  if i = z then Process.single 1 else (readRight A B).seq P

def retry (A : Type) [Reg A] [Fintype A] [DecidableEq A] (v : Ket (B × C)) (z : C) :
    ℕ → Process A (A × B)
  | 0 => Process.single (zeroIn A B)
  | t+1 => (attempt A v).bind (afterTrial z (retry A v z t))

def attemptPrice (B C : Type) [Reg B] [Reg C] (g : ℕ) :=
  width (B × C)+9*g+width C+width B

theorem retry_cost (hv : Ready 3 v g k) (t : ℕ) :
    Runtime (retry A v z t) (fun _ => width B + t * attemptPrice B C g) := by
  induction t with
  | zero => simpa [retry] using Runtime.reset A B
  | succ t ih =>
    have h (i : C) : Runtime (afterTrial z (retry A v z t) i)
        (fun _ => width B+(width B+t*attemptPrice B C g)) := by
      unfold afterTrial
      by_cases hi : i = z
      · rw [if_pos hi]
        exact (Runtime.coherent Discrete.skip).mono (fun _ => Nat.zero_le _)
      · rw [if_neg hi]
        exact (Runtime.read A B).seq ih
    rw [retry]
    exact ((attempt_cost (A := A) hv).bind (G := fun i => afterTrial (C := C) z (retry A v z t) i)
      (u := fun _ _ => width B+(width B+t*attemptPrice B C g)) (fun i => h i)).mono
      (k := fun _ => width B + (t+1) * attemptPrice B C g)
      (fun _ => by apply le_of_eq; unfold attemptPrice; ring)

def prob (v : Ket (B × C)) (z : C) := len (piece v z)^2

omit [Reg B] [Reg C] [DecidableEq B] [DecidableEq C] in
theorem total_prob (hv : len v = 1) : ∑ i, prob v i = 1 := by
  change ∑ i, len (fun x => v (x,i))^2 = 1
  rw [← len_sq_fibers,hv,one_pow]

omit [Reg B] [Reg C] [DecidableEq B] [DecidableEq C] in
theorem prob_le (hv : len v = 1) (z : C) : prob v z ≤ 1 :=
  (single_le_sum (f := prob v) (fun _ _ => sq_nonneg _) (mem_univ z)).trans_eq (total_prob hv)

omit [Reg A] [Reg B] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem tensor_weight (X : Sq A) (y : Ket B) (a : ℝ) (ha : 0 ≤ a) :
    tensor X (pureState ((a:ℂ) • y)) = ((a^2:ℝ):ℂ) • tensor X (pureState y) := by
  rw [pure_smul,Complex.norm_of_nonneg ha]
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [tensor_entry,smul_apply,smul_eq_mul]
  ring

omit [Reg A] [Reg B] [Reg C] [Fintype C] in
theorem after_trial_act (he : piece v z = (len (piece v z):ℂ) • y)
    (X : Sq A) (i : C) :
    (afterTrial z P i).act (appendKet A (piece v i) * X * (appendKet A (piece v i))ᴴ) =
    (prob v i : ℂ) • P.act X +
      (if i = z then (prob v z : ℂ) • (tensor X (pureState y) - P.act X) else 0) := by
  rw [append_act,afterTrial]
  split
  · subst i
    rw [Process.single_act,Matrix.one_mul,conjTranspose_one,Matrix.mul_one,
      he,tensor_weight _ _ _ (len_nonneg _),smul_sub]
    unfold prob
    abel
  · rw [Process.seq_act,readRight_tensor,pure_trace,Process.act_smul,add_zero]
    rfl

omit [Reg A] [Reg B] [Reg C] in
theorem retry_step (hv : len v = 1) (he : piece v z = (len (piece v z):ℂ) • y)
    (P : Process A (A × B)) (X : Sq A) :
    ((attempt A v).bind (afterTrial z P)).act X -
      (Process.single (appendKet A y)).act X =
    ((1-prob v z : ℝ):ℂ) • (P.act X - (Process.single (appendKet A y)).act X) := by
  rw [Process.bind_act,Process.single_act,append_act]
  change (∑ i : C, (afterTrial z P i).act
    (appendKet A (piece v i) * X * (appendKet A (piece v i))ᴴ)) - _ = _
  simp only [after_trial_act he,sum_add_distrib,← sum_smul,← Complex.ofReal_sum,
    total_prob hv,Complex.ofReal_one,one_smul,sum_ite_eq',mem_univ,↓reduceIte,
    Complex.ofReal_sub,sub_smul,smul_sub]
  abel

end LinearQFT.Compiler
