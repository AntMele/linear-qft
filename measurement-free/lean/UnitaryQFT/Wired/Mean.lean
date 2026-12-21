import UnitaryQFT.Wired.Pull

/-! Averaging a diagonal circuit over an extra word uses two passes of Hadamards. Two additional Hadamards implement multiplication by one half on the zero block. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {n s g : ℕ}

def mix (s : ℕ) : Circuit (Word s) :=
  literal (n:=s) (a:=0) (Equiv.refl _) (spread s)

theorem mix_size (s : ℕ) : Size (mix s) s := by
  apply (literal_size _ _).mono
  simp [spread_length]

theorem config_word (s : ℕ) : config (A:=Word s) (w:=s) (Equiv.refl _) 0 = bitsEquiv s := by
  funext x i
  exact (initial_holds (A:=Word s) (w:=s) (Equiv.refl _) 0).read x i

theorem mix_has (s : ℕ) : Has (mix s) (plusGate s) := by
  unfold mix plusGate
  rw [←config_word]
  exact literal_has _ _

def mean (s : ℕ) (c : Circuit (A × Word s)) : Circuit A :=
  hide (b:=s) (Equiv.refl _) (around (right (mix s) A) c)

theorem mean_size {c : Circuit (A × Word s)} (h : Size c g) : Size (mean s c) (g+9*s) :=
  ((around_size ((mix_size s).right A) h).hide (b:=s) (Equiv.refl _)).mono (by omega)

def half (A : Type) [Reg A] : Circuit A :=
  hide (b:=2) (Equiv.refl _) (right (mix 2) A)

theorem half_size (A : Type) [Reg A] : Size (half A) 4 :=
  ((mix_size 2).right A).hide (b:=2) (Equiv.refl _)

theorem mix_entry (i : Word s) : plusGate s i 0 = sc s := by
  simpa [mul_basis,plus] using congrFun (plus_zero s) i

variable [DecidableEq A]

theorem half_has (A : Type) [Reg A] [DecidableEq A] :
    Has (half A) (diagonal fun _ => (1:ℂ)/2) := by
  have he : sc 2 = 1/2 := by norm_num [sc,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  convert ((mix_has 2).right A).hide (b:=2) (Equiv.refl _) using 1
  ext i j
  simp [onRight_apply,mix_entry,he,diagonal_apply]

theorem mean_has [Fintype A] {c : Circuit (A × Word s)} {f : A × Word s → ℂ}
    (h : Has c (diagonal f)) :
    Has (mean s c) (diagonal fun x => (∑ i, f (x,i)) / 2^s) := by
  have hh := (mix_has s).right A
  have hc := ((hh.seq h).seq hh.adj).hide (b:=s) (Equiv.refl _)
  have hs : star (sc s) = sc s := by simp [sc]
  convert hc using 1
  ext x y
  rw [submatrix_apply,←mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [zeros_word,Matrix.mul_diagonal,conjTranspose_apply,onRight_apply,mix_entry,
    apply_ite (star : ℂ → ℂ),hs,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,if_true]
  by_cases hxy : x = y
  · subst y
    simp only [if_true, diagonal_apply_eq, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv,← sc_mul]
    ring
  · simp [hxy,Ne.symm hxy]

def boost (e : Pos A ≃ Fin n) (c : Circuit A) := amplifyList e (seq (half A) c)

omit [DecidableEq A] in
theorem boost_size {c : Circuit A} (h : Size c g) (e : Pos A ≃ Fin n) :
    Size (boost e c) (891*(4+g)+129) := ((half_size A).seq h).amplifyList e

theorem boost_has [Fintype A] {c : Circuit A} {f : A → ℂ}
    (hc : Has c (diagonal f)) (e : Pos A ≃ Fin n) :
    Has (boost e c) (diagonal fun z => f z*(3-f z*conj (f z))/2) := by
  have h := ((half_has A).seq hc).amplifyList e
  rw [cubic,diagonal_mul_diagonal,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_mul_diagonal] at h
  convert h using 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Pi.star_apply]
    ring
  · simp [hij]

end UnitaryQFT.Preprocessing.Wired
