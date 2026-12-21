import UnitaryQFT.Calibration.Contraction
import LinearQFT.Fourier.Digits

/-! The two tables in Appendices D and E give polynomials in the
same root of unity. We reduce each exponent modulo 2^s as we insert
it and use a single denominator for the whole coefficient vector. -/
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT Exact Finset
open scoped ComplexConjugate
variable {s d b : ℕ}

abbrev Poly (s : ℕ) := Word s → ℤ

def coord (z : Coeff) (j : Fin 4) : ℤ :=
  if j = 0 then z.a else if j = 1 then z.b else if j = 2 then z.c else z.d

theorem coord_small {z : Coeff} (h : z.Small d) (j : Fin 4) : |coord z j| ≤ 2^d := by
  obtain ⟨_,_,_,_⟩ := h
  unfold coord
  split_ifs <;> assumption

def idx (x y : Word s) (j : Fin 4) : Word s := j.val * 2^(s-3) - x*y

def atom (A : Data s) (x y : Word s) (j : Fin 4) (e : Word s) : ℤ :=
  if idx x y j = e then coord (A x y) j else 0

def collect (A : Data s) : Poly s :=
  fun e => ∑ x, ∑ y, ∑ j, atom A x y j e

noncomputable def eval (c : Poly s) (D : ℕ) : ℂ :=
  (∑ e, (c e:ℂ) * χ e) / 2^D

noncomputable def mass (c : Poly s) (D : ℕ) : ℝ :=
  (∑ e, |(c e : ℝ)|) / 2^D

noncomputable def sumPhase (A : Data s) (d : ℕ) : ℂ :=
  ∑ x, ∑ y, value A d x y * conj (χ (x*y))

theorem idx_phase (hs : 3 ≤ s) (x y : Word s) (j : Fin 4) :
    χ (idx x y j) = Coeff.ζ^j.val * conj (χ (x*y)) := by
  rw [idx,χ_sub]
  congr 1
  have he : χ (1 : Word 3) = Coeff.ζ := by
    rw [χ_turn,turn,phase,Coeff.ζ,show (1 : Word 3).val = 1 by decide]
    push_cast; ring_nf
  have hf : χ ((2 : Word s)^(s-3)) = Coeff.ζ := by
    simpa [scaled] using (χ_scaled hs 1).trans (by simpa using he)
  generalize j.val = n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,χ_add,ih,hf,pow_succ]

theorem atom_eval (hs : 3 ≤ s) (A : Data s) (x y : Word s) (d : ℕ) :
    (∑ j, ∑ e, (atom A x y j e : ℂ) * χ e) / 2^d =
      value A d x y * conj (χ (x*y)) := by
  simp only [atom,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    if_true,idx_phase hs]
  simp [Fin.sum_univ_succ,coord,value,Coeff.val]
  ring

theorem collect_eval (hs : 3 ≤ s) (A : Data s) (d k : ℕ) :
    eval (collect A) (d+k) = sumPhase A d / 2^k := by
  rw [eval,pow_add,←div_div]
  unfold collect
  congr 1
  simp only [Int.cast_sum,sum_mul]
  rw [sum_comm]
  unfold sumPhase
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm,atom_eval hs]

theorem partial_bound {A : Data s} (h : Stable A d) (e : Word s)
    (X Y : Finset (Word s)) (J : Finset (Fin 4)) :
    |∑ x ∈ X, ∑ y ∈ Y, ∑ j ∈ J, atom A x y j e| ≤ (2:ℤ)^(d+2*s+2) := by
  have ha (x y : Word s) (j : Fin 4) : |atom A x y j e| ≤ (2:ℤ)^d := by
    unfold atom; split
    · exact coord_small (h x y).small j
    · simp
  calc
    _ ≤ ∑ _x ∈ X, ∑ _y ∈ Y, ∑ _j ∈ J, (2:ℤ)^d :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ =>
          (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ha x y j)))
    _ ≤ (2:ℤ)^s * (2^s * (4 * 2^d)) := by
      simp only [sum_const,nsmul_eq_mul]
      gcongr
      · exact_mod_cast (show X.card ≤ 2^s by simpa using X.card_le_univ)
      · exact_mod_cast (show Y.card ≤ 2^s by simpa using Y.card_le_univ)
      · exact_mod_cast (show J.card ≤ 4 by simpa using J.card_le_univ)
    _ = _ := by rw [pow_add,pow_add,mul_comm 2 s,pow_mul]; ring

theorem collect_small {A : Data s} (h : Stable A d) (e : Word s) :
    |collect A e| ≤ (2:ℤ)^(d+2*s+2) :=
  partial_bound h e univ univ univ

end UnitaryQFT.Preprocessing.Calibration
