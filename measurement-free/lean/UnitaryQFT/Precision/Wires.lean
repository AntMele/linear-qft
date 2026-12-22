import UnitaryQFT.Precision.Scaled
import UnitaryQFT.Classical.GateUnitary

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Bit masks and the action of an instruction on a state vector. -/

abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def mix (f x : Bits n) : Bits n := fun i => f i ^^ x i
def pin (i : Fin n) : Bits n := fun j => decide (j = i)
def toggle (i : Fin n) := mix (pin i)
def cnot (i j : Fin n) (x : Bits n) := Function.update x j (x j ^^ x i)

@[simp] theorem mix_apply (f x : Bits n) (i : Fin n) : mix f x i = (f i ^^ x i) := rfl
@[simp] theorem toggle_self (i : Fin n) (x : Bits n) : toggle i x i = !(x i) := by
  simp [toggle,pin]
@[simp] theorem toggle_other {i j : Fin n} (h : j ≠ i) (x : Bits n) : toggle i x j = x j := by
  simp [toggle,pin,h]

theorem toggle_twice (i : Fin n) : Function.Involutive (toggle i) := by
  intro x; funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem mix_toggle (i : Fin n) (f x : Bits n) :
    mix f (toggle i x) = toggle i (mix f x) := by
  funext j; by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem cnot_twice {i j : Fin n} (h : i ≠ j) : Function.Involutive (cnot i j) := by
  intro x
  simp [cnot,h,Function.update_idem,Function.update_eq_self]

theorem cnot_mix (i j : Fin n) (f x : Bits n) :
    cnot i j (mix f x) = mix (cnot i j f) (cnot i j x) := by
  funext k; by_cases h : k = j
  · subst k; simp [cnot]; cases f i <;> cases f j <;> cases x i <;> cases x j <;> rfl
  · simp [cnot,h]

def sg (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem sg_false : sg false = 1 := rfl
@[simp] theorem sg_true : sg true = -1 := rfl
@[simp] theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp
theorem sg_xor (b c : Bool) : sg (b ^^ c) = sg b * sg c := by cases b <;> cases c <;> simp
@[simp] theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp
@[simp] theorem conj_sg (b : Bool) : conj (sg b) = sg b := by cases b <;> simp
@[simp] theorem norm_sg (b : Bool) : ‖sg b‖ = 1 := by cases b <;> simp

/-- A Boolean function whose sign changes by a fixed factor under each
translation. This represents the diagonal part of a Pauli string. -/
def Good (z : Bits n → Bool) : Prop :=
  ∀ f, ∃ b, ∀ x, z (mix f x) = (b ^^ z x)

theorem good_zero : Good (fun _ : Bits n => false) := fun _ => ⟨false,fun _ => rfl⟩
theorem good_bit (i : Fin n) : Good (fun x => x i) := fun f => ⟨f i,fun _ => rfl⟩
theorem Good.xor {z w : Bits n → Bool} (h : Good z) (h' : Good w) :
    Good (fun x => z x ^^ w x) := by
  intro f; obtain ⟨b,hb⟩ := h f; obtain ⟨c,hc⟩ := h' f
  refine ⟨b ^^ c, fun x => ?_⟩
  dsimp only; rw [hb,hc]; cases b <;> cases c <;> cases z x <;> cases w x <;> rfl

theorem Good.comp {z : Bits n → Bool} (h : Good z) (i j : Fin n) :
    Good (z ∘ cnot i j) := by
  intro f; obtain ⟨b,hb⟩ := h (cnot i j f)
  refine ⟨b,fun x => ?_⟩; rw [Function.comp_apply,cnot_mix,hb]; rfl

def hstep (i : Fin n) (ψ : Ket (Bits n)) : Ket (Bits n) :=
  fun x => (sg (x i)*ψ x + ψ (toggle i x))/rt

theorem hstep_eq (i : Fin n) (ψ : Ket (Bits n)) :
    hstep i ψ = (Gate.H i).matrix *ᵥ ψ := by
  funext x
  have he (y : Bits n) : (Gate.H i).matrix x y =
      (if y = x then sg (x i)/rt else 0) +
      (if y = toggle i x then 1/rt else 0) := by
    have hu : x = Function.update y i (x i) ↔ y = x ∨ y = toggle i x := by
      constructor
      · intro hh
        have h (j : Fin n) (hj : j ≠ i) : y j = x j := by
          exact (Function.update_of_ne hj (x i) y).symm.trans (congrFun hh j).symm
        by_cases hi : y i = x i
        · exact .inl (funext fun j => if e : j = i then by rw [e,hi] else h _ e)
        · right; funext j; by_cases hj : j = i
          · subst j; simp; cases hy : y i <;> cases hx : x i <;> simp_all
          · rw [toggle_other hj,h _ hj]
      · rintro (rfl|rfl)
        · exact (Function.update_eq_self i _).symm
        · funext j; by_cases hj : j = i
          · subst j; simp
          · simp [hj]
    have hn : toggle i x ≠ x := fun h => by
      have hh := congrFun h i; simp at hh
    have hsc : sc 1 = 1 / rt := by simp [sc,rt,t]
    simp only [Gate.matrix,Matrix.of_apply,hu,LinearQFT.hadamard,hsc]
    by_cases h : y = x
    · subst y; cases x i <;> simp [Ne.symm hn,div_eq_mul_inv]
    by_cases he : y = toggle i x
    · subst y; simp [hn]
    simp [h,he]
  simp only [hstep,Matrix.mulVec,dotProduct,he,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  ring

theorem cnot_eq {i j : Fin n} (h : i ≠ j) (ψ : Ket (Bits n)) :
    ψ ∘ cnot i j = (Gate.CNOT i j h).matrix *ᵥ ψ := by
  funext x
  have e (y : Bits n) : x = cnot i j y ↔ cnot i j x = y := by
    constructor
    · rintro rfl; exact cnot_twice h _
    · rintro rfl; exact (cnot_twice h _).symm
  change _ = ∑ y, (if x = cnot i j y then (1:ℂ) else 0) * ψ y
  simp [e]

def phaseT (s b : Bool) : ℂ := if b then sg s * χ (1 : Word 3) else 1

def evolve (s : Bool) (ψ : Ket (Bits n)) : Gate n → Ket (Bits n)
  | .H i => hstep i ψ
  | .T i => fun x => phaseT s (x i) * ψ x
  | .CNOT i j _ => ψ ∘ cnot i j

def state (s : Bool) (gs : List (Gate n)) (x : Bits n) : Ket (Bits n) :=
  gs.foldl (evolve s) (basis x)

theorem state_snoc (s : Bool) (gs : List (Gate n)) (x : Bits n) (g : Gate n) :
    state s (gs ++ [g]) x = evolve s (state s gs x) g := by simp [state]

theorem evolve_false (ψ : Ket (Bits n)) (g : Gate n) : evolve false ψ g = g.matrix *ᵥ ψ := by
  cases g with
  | H i => exact hstep_eq _ _
  | CNOT i j h => exact cnot_eq h _
  | T i =>
    funext x
    simp [evolve,phaseT,Gate.matrix,mulVec,dotProduct,diagonal_apply]

theorem state_eq (gs : List (Gate n)) (x : Bits n) :
    state false gs x = run gs *ᵥ basis x := by
  induction gs using List.reverseRecOn with
  | nil => simp [state,run]
  | append_singleton gs g ih =>
    rw [state_snoc,evolve_false,ih,run_append,run_single,mulVec_mulVec]

theorem state_len (s : Bool) (gs : List (Gate n)) (x : Bits n) :
    len (state s gs x) = 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp [state]
  | append_singleton gs g ih =>
    rw [state_snoc,← ih]
    cases g with
    | H i => rw [evolve,hstep_eq]; exact (Gate.alphabet _).discrete.iso _
    | CNOT i j h => rw [evolve,cnot_eq h]; exact (Gate.alphabet _).discrete.iso _
    | T i =>
      have nn (v : Ket (Bits n)) : 0 ≤ len v := norm_nonneg _
      apply (sq_eq_sq₀ (nn _) (nn _)).mp
      rw [len_sq,len_sq]
      apply Finset.sum_congr rfl
      intro y _
      cases e : y i <;> simp [evolve,phaseT,e]

end UnitaryQFT.Precision
