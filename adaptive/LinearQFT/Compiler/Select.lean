import LinearQFT.Compiler.Rounding

/-! A single trial. Projecting the work bits onto zero averages the signs. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Sign
variable {w : ℕ}

abbrev Flags (w : ℕ) := Bool × Word w

def raw (w : ℕ) (c : ℂ) : Ket Bool :=
  fun x => (1/2:ℂ)*sc 1*approx w (amp c x)

theorem plus_bit : Ready 3 (cat 1) 1 0 := by
  refine ⟨_,Gates.H,?_⟩
  funext b
  rw [mul_basis,zeros_bool]
  simp [hadamard,cat,amp]

def flags (w : ℕ) := pairKet (cat 1) (plus w)

theorem flags_ready (w : ℕ) : Ready 3 (flags w) (w+1) 0 :=
  plus_bit.pair (plus_cost w)

theorem mean {c : ℂ} (hc : ‖c‖ = 1) (w : ℕ) (x : Bool) :
    (∑ u : Flags w, mark (table w c) (x,u)) = 2^w * approx w (amp c x) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [mark,↓reduceIte,Bool.false_eq_true,one_mul,← mul_sum,
    flip_sum (table_le w hc _)]
  simp [table,parts,approx]
  ring

theorem zero_entry {c : ℂ} (hc : ‖c‖ = 1) {V : Sq (Flags w)}
    (hv : V *ᵥ basis (zeros (Flags w)) = flags w) (x : Bool) :
    (onRight Bool Vᴴ *ᵥ (diagonal (mark (w := w) (table w c)) *ᵥ
      pairKet (cat 1) (flags w))) (x,zeros (Flags w)) = raw w c x := by
  have he (f : Flags w) : V f (zeros (Flags w)) = sc 1 * sc w := by
    rw [mul_basis] at hv
    simpa [flags,pairKet,cat,amp,plus] using congrFun hv f
  have hs (p : ℕ) : star (sc p) = sc p := by simp [sc]
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [onRight_apply,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,
    ↓reduceIte,diag_vec,conjTranspose_apply,he,StarMul.star_mul,hs]
  have he' (u : Flags w) : pairKet (cat 1) (flags w) (x,u) = sc 1*(sc 1*sc w) := by
    simp [flags,pairKet,cat,amp,plus]
  simp only [he',← sum_mul,← mul_sum,mean hc]
  have h₁ := sc_mul 1
  have h₂ := sc_mul w
  unfold raw
  calc
    _ = sc 1*(sc 1*sc 1)*(sc w*sc w)*2^w*approx w (amp c x) := by ring
    _ = _ := by rw [h₁,h₂]; field_simp

def trialGates (w : ℕ) := (w+1)+(1+4*cost w+((w+1)+1))

theorem trial_ready (w : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ v : Ket (Bool × Flags w), Ready 3 v (trialGates w) (w+3) ∧
      (fun x => v (x,zeros (Flags w))) = raw w c := by
  obtain ⟨V,hV,hv⟩ := flags_ready w
  have hx := ((plus_bit.pair (flags_ready w)).thenGate
    (table_phase _ (table_le w hc)).gate).thenGate (hV.adjoint.right Bool)
  exact ⟨_,hx.mono le_rfl (by omega),funext (zero_entry hc hv)⟩

end Sign

end LinearQFT.Compiler
