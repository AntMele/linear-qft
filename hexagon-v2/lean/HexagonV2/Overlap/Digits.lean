import UnitaryQFT.Fourier.Kernel

/-!
# The two changes of coordinates

Digit zero is the least significant input word. The transform indexed
by i acts on words i+1 and i. The unpaired word is word zero.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

abbrev Words (M n : ℕ) := Fin n → ZMod M

def digit (x : ZMod (M^g)) (i : Fin g) : ZMod M :=
  ↑(x.val / M^i.val)

omit [NeZero M] in
theorem digit_val (x : ZMod (M^g)) (i : Fin g) :
    (digit x i).val = (x.val / M^i.val) % M := ZMod.val_natCast _ _

theorem digits_determine {x y : ℕ} (hx : x < M^g) (hy : y < M^g)
    (h : ∀ i : Fin g, x / M^i.val % M = y / M^i.val % M) : x = y := by
  induction g generalizing x y with
  | zero => simp at hx hy; omega
  | succ g ih =>
    have h₀ : x % M = y % M := by simpa using h 0
    rw [pow_succ] at hx hy
    have hu := ih ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr hy) (fun i => by
        simpa [Nat.div_div_eq_div_mul,pow_succ'] using h i.succ)
    exact (Nat.mod_add_div x M).symm.trans (by rw [h₀,hu,Nat.mod_add_div])

def digits (M g : ℕ) [NeZero M] : ZMod (M^g) ≃ Words M g :=
  Equiv.ofBijective digit <| (Fintype.bijective_iff_injective_and_card _).mpr (by
    constructor
    · intro x y he
      apply ZMod.val_injective
      exact digits_determine (ZMod.val_lt x) (ZMod.val_lt y)
        (fun i => by simpa only [digit_val] using congrArg ZMod.val (congrFun he i))
    · simp [Words,ZMod.card])

def pair (x y : ZMod M) : ZMod (M^2) := ↑(M*x.val+y.val)

theorem pair_val (x y : ZMod M) : (pair x y).val = M*x.val+y.val := by
  apply ZMod.val_cast_of_lt
  calc
    _ < M*(x.val+1) := by rw [mul_add,mul_one]; gcongr; exact ZMod.val_lt _
    _ ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (ZMod.val_lt _)

theorem pair_inj {x y u v : ZMod M} (h : pair x y = pair u v) : x = u ∧ y = v := by
  have he := congrArg ZMod.val h
  rw [pair_val,pair_val] at he
  have h₁ : y.val = v.val := by
    simpa [Nat.mod_eq_of_lt (ZMod.val_lt y),Nat.mod_eq_of_lt (ZMod.val_lt v)]
      using congrArg (· % M) he
  rw [h₁] at he
  exact ⟨ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos M)
    (Nat.add_right_cancel he)),ZMod.val_injective _ h₁⟩

def join (M : ℕ) [NeZero M] : ZMod M × ZMod M ≃ ZMod (M^2) :=
  Equiv.ofBijective (fun p => pair p.1 p.2) <|
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => Prod.ext (pair_inj h).1 (pair_inj h).2,by simp [ZMod.card,sq]⟩

/-- The centered representative of a frequency. -/
def signed (k : ZMod M) : ℤ :=
  if 2*k.val < M then (k.val:ℤ) else (k.val:ℤ)-M

theorem signed_cast (k : ZMod M) : (signed k : ZMod M) = k := by
  unfold signed
  split <;> simp

theorem signed_abs (k : ZMod M) : |signed k| = (min k.val (M-k.val) : ℕ) := by
  have := ZMod.val_lt k
  unfold signed
  split
  · rw [abs_of_nonneg (by positivity),min_eq_left (by omega)]
  · rw [abs_of_nonpos (by omega),min_eq_right (by omega)]; omega

end HexagonV2.Overlap
