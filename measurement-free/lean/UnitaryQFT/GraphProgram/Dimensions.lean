import UnitaryQFT.GraphProgram.Charge

/-! Compute the recursive dimensions at the paper's seed width. We search just two exponents. Testing the lower size constraint by a logarithm avoids forming a double exponential for an unsuccessful candidate. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

open Fixed Filter
variable {s k p a j z : ℕ}

def places (s : ℕ) := 8*paperWidth s
def base (k z : ℕ) := 2^z*(2^k)^2
def range (s : ℕ) := List.range (Nat.log 2 (800*s)+1)

def Good (s k a j : ℕ) : Prop :=
  let q := paperWidth s
  let p := 8*q
  let C := Coord k
  p ≤ s ∧ logSize s ^ 3 ≤ q ∧ s ≤ 2^q ∧ 4 ≤ q ∧
  p ≤ 2^(2*a) ∧ 4*a*p < 2^j ∧ 4*columns (span a j) C ≤ 2^p ∧
  9*((s+q-1)/q) ≤ span a j * Fintype.card C ∧
  400*s ≤ Fixed.bits p a j C ∧ Fixed.bits p a j C < 800*s

def fitsSize (s k : ℕ) (u : ℕ × ℕ) :=
  let a := base k u.1
  let j := u.2
  let q := paperWidth s
  let p := 8*q
  let r := (2*k)^10
  let m := 4*r*(span a j*p)
  decide (p ≤ s ∧ logSize s ^ 3 ≤ q ∧ Nat.clog 2 s ≤ q ∧ 4 ≤ q ∧
    Nat.clog 2 p ≤ 2*a ∧ 4*a*p < 2^j ∧ Nat.clog 2 (4*(3*span a j*r)) ≤ p ∧
    9*((s+q-1)/q) ≤ span a j*r ∧ 400*s ≤ m ∧ m < 800*s)

theorem fits_iff (s k : ℕ) (u : ℕ × ℕ) :
    fitsSize s k u = true ↔ Good s k (base k u.1) u.2 := by
  simp only [fitsSize,Good,Coord,Fixed.bits_eq,columns,Fintype.card_fin,
    decide_eq_true_eq,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

def params (s k : ℕ) :=
  (((range s).product (range s)).find? (fitsSize s k)).getD (0,0)

theorem places_pos (s : ℕ) : 0 < places s := by unfold places paperWidth;positivity
theorem base_pos (k z : ℕ) : 0 < base k z := by unfold base; positivity

theorem limits (hk : 0 < k) (h : Good s k a j) :
    span a j ≤ 2^(places s) ∧ span a j * places s < 800*s := by
  have hc : 0 < Fintype.card (Coord k) := by rw [Fintype.card_fin];positivity
  have ht := h.2.2.2.2.2.2.1
  have hu := h.2.2.2.2.2.2.2.2.2
  rw [bits_eq] at hu
  refine ⟨?_,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hu⟩
  unfold columns at ht
  have := Nat.le_mul_of_pos_right (3*span a j) hc
  unfold places
  omega

theorem in_range (hk : 0 < k) (h : Good s k (base k z) j) :
    (z,j) ∈ (range s).product (range s) := by
  have hu := (limits hk h).2
  have h₁ : 2^z ≤ base k z := Nat.le_mul_of_pos_right _ (by positivity)
  have h₂ : base k z ≤ span (base k z) j := by
    unfold span half
    have := Nat.le_mul_of_pos_right (2*base k z) (by positivity : 0 < 2^j)
    omega
  have h₃ : 2^j ≤ span (base k z) j := by
    unfold span half
    have := Nat.le_mul_of_pos_left (2^j) (show 0 < 2*base k z by have := base_pos k z;omega)
    omega
  have hv := (Nat.le_mul_of_pos_right _ (places_pos s)).trans hu.le
  exact List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ.mpr (Nat.le_log_of_pow_le
    (by decide) (h₁.trans (h₂.trans hv)))),List.mem_range.mpr (Nat.lt_succ.mpr
      (Nat.le_log_of_pow_le (by decide) (h₃.trans hv)))⟩

theorem sizes (hk : 0 < k) :
    ∀ᶠ s in atTop, Good s k (base k (params s k).1) (params s k).2 := by
  have hc : 0 < Fintype.card (Coord k) := by rw [Fintype.card_fin];positivity
  filter_upwards [paper_sizes k hc] with s h
  obtain ⟨p,q,a,j,z,rfl,rfl,h₁,h₂,h₃,h₄,rfl,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  have hg : Good s k (base k z) j := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
  have he := (fits_iff s k (z,j)).mpr hg
  unfold params
  cases hx : ((range s).product (range s)).find? (fitsSize s k) with
  | none => exact False.elim (List.find?_eq_none.mp hx _ (in_range hk hg) he)
  | some u => exact (fits_iff _ _ _).mp (List.find?_some hx)

end UnitaryQFT.Preprocessing.Graph.Program
