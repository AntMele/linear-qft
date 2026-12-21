import UnitaryQFT.Shifts.Layer
import UnitaryQFT.Synthesis.ScalarCalibrate
import UnitaryQFT.Synthesis.Assembly

/-!
Removing the common factor in a finite batch of product phases. It suffices
to implement the signed average to five extra bits, at the maximal number
of pairs. Smaller batches can use zero inputs in the remaining positions.
-/

noncomputable section
namespace UnitaryQFT.Batch
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

variable {s m l q r g : ℕ} {δ : ℝ} {c : ℂ}

theorem mean_residual (f : Pair s → ℂ) (hf : ∀ b, ‖f b - 1‖ ≤ δ) :
    ‖coefficient f 0 - 1‖ ≤ δ := by
  have he : coefficient (fun b => f b - 1) 0 = coefficient f 0 - 1 := by
    have hc := coefficient_constant (s := s) 1 0
    rw [if_pos rfl] at hc
    simp only [coefficient, sub_mul, sum_sub_distrib, sub_div]
    exact congrArg (coefficient f 0 - ·) hc
  rw [← he]
  exact mean_bound _ hf

/-- The factor 3/4 leaves room for a loss of 1/3 in the power of the
average. The loss is at most the number of copies times the local error. -/
theorem batch_scale_lower (f : Pair s → ℂ) (hf : ∀ b, ‖f b - 1‖ ≤ δ)
    (hsize : (m:ℝ)*δ ≤ 1/3) : 1/2 ≤ ‖(3/4:ℂ) * coefficient f 0 ^ m‖ := by
  let z := coefficient f 0
  have hz : -δ ≤ ‖z‖ - 1 := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one, norm_sub_rev] at hh
    have he : ‖z - 1‖ ≤ δ := mean_residual f hf
    linarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ ‖z‖ - 1 by linarith [norm_nonneg z]) m
  rw [show 1+(‖z‖-1) = ‖z‖ by ring] at hb
  change 1/2 ≤ ‖(3/4:ℂ) * z ^ m‖
  norm_num [norm_mul, norm_div, norm_pow]
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m)]

theorem batch_scale_dyadic (f : Pair s → ℂ) (hf : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*s))
    (hm : 3*m ≤ (2:ℕ)^(16*s)) : 1/2 ≤ ‖(3/4:ℂ) * coefficient f 0 ^ m‖ := by
  apply batch_scale_lower f hf
  have hm' : 3*(m:ℝ) ≤ (2:ℝ)^(16*s) := by exact_mod_cast hm
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith

theorem calibrate_products (hc : 1/2 ≤ ‖c‖)
    (h : ApproxBlock (c • products q r) g (1/(2:ℝ)^(l+5)+1/(2:ℝ)^(l+5))) :
    ApproxBlock (products q r) (Twirl.finalCost g (l+5)) (1/(2:ℝ)^l) := by
  have hi : IsIso (products q r) := by
    apply diagonal_iso
    intro x
    rw [ideal_product]
    simp [norm_prod]
  apply (Twirl.remove_factor hi hc h (l+5)).mono le_rfl
  rw [pow_add]
  field_simp
  norm_num

variable {α : ℝ} {R K Ω : Type} [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
  [Fintype Ω] [Nonempty Ω] {C : ℕ}
  {G H : Matrix (Groups R) (Fin r) ℤ} {E : Matrix K (Groups R) ℤ}

theorem Codes.products (hc : Codes α C G H E)
    (hq : 0 < q) (hsize : (C:ℝ) ≤ (2*q : ℕ) * α)
    (M : Ω → Matrix (Groups R) (Groups R) ℤ)
    (rows : Finset (Groups R) → Finset (Groups R))
    (hr : ∀ S, ∀ i ∈ rows S, i.2.1 = true)
    (f : Pair (2*q) → ℂ) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ b, ‖f b‖ ≤ 1)
    (hδ : ∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*(2*q)))
    (hm : 3 * Fintype.card (Fin r ⊕ Groups R) ≤ (2:ℕ)^(16*(2*q)))
    (hl : l+5 ≤ (2*q)*(cutoff α r+1))
    (hu : ApproxBlock (batch (cutoff α r) G H M E rows (localGate f)) g (1/(2:ℝ)^(l+5))) :
    ApproxBlock (Shifts.products q r) (Twirl.finalCost g (l+5)) (1/(2:ℝ)^l) := by
  apply calibrate_products (batch_scale_dyadic f hδ hm)
  have he := hc.error M rows hr (B := 2*q) (by omega) hsize le_rfl f hzero hf hδ
  simp only [Fintype.card_fin] at he
  obtain ⟨U,hu,hu'⟩ := hu
  refine ⟨U,hu,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hu' (he.trans ?_))⟩
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hl)

end UnitaryQFT.Batch

namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Circuit Finset Matrix Shifts
open scoped Matrix.Norms.L2Operator

variable {q r m p l g : ℕ} {δ : ℝ}

def zeroPad (m : ℕ) (x : Fin r → Word q) (i : Fin m) :=
  if hi : i.val < r then x ⟨i.val,hi⟩ else 0

def padPairs (m : ℕ) (x : Args q r) : Args q m :=
  (zeroPad m x.1, zeroPad m x.2)

theorem padPairs_proj : Projection (padPairs (q := q) (r := r) m) := by
  have slice (i : Fin m) : Projection (fun x : Fin r → Word (2*q) => zeroPad m x i) := by
    by_cases hi : i.val < r
    · refine fun j => .inr ⟨(⟨i.val,hi⟩,j),fun x => ?_⟩
      simp only [zeroPad,dif_pos hi]
      rfl
    · simpa only [zeroPad,dif_neg hi] using
        (Projection.const (A := Fin r → Word (2*q)) (0 : Word (2*q)))
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ((slice i).comp Projection.fst) j
  · exact ((slice i).comp Projection.snd) j

theorem padPairs_eq (hr : r ≤ m) :
    products q r = pull (padPairs m) (products q m) := by
  unfold pull products
  congr 1
  funext x
  rw [diagonal_apply_eq, Batch.ideal_product,Batch.ideal_product]
  apply Fintype.prod_of_injective (Fin.castLEEmb hr) (Fin.castLEEmb hr).injective
  · intro j hj
    have h : ¬ j.val < r := fun hjr => hj ⟨⟨_,hjr⟩, rfl⟩
    simp [padPairs,zeroPad,h]
  · intro i
    change χ (x.1 i * x.2 i) = χ (zeroPad m x.1 ⟨i.val,by omega⟩ *
      zeroPad m x.2 ⟨i.val,by omega⟩)
    simp [zeroPad]

/-- A padded copy, the larger circuit and its uncopy give the same
operator error even if the implementation is not diagonal. -/
theorem subset_products (hr : r ≤ m) (hb : ApproxBlock (products q m) g δ) :
    ApproxBlock (products q r) (g+12*(q*m)) δ := by
  rw [padPairs_eq hr]
  obtain ⟨U,hu,herr⟩ := hb
  have ht := pull_compiles (padPairs_proj (q:=q) (r:=r)) hu
  rw [args_width, ← Nat.mul_assoc] at ht
  exact ⟨_,ht,(pull_error _ _ _).trans herr⟩

theorem batch_room {C : ℕ} {R K : Type} [Fintype R] [Fintype K] {α : ℝ}
    {G H : Matrix (Batch.Groups R) (Fin r) ℤ} {E : Matrix K (Batch.Groups R) ℤ}
    (hc : Batch.Codes α C G H E) (hC : C ≤ 2^p) (hr : r ≤ 2^p) :
    3 * Fintype.card (Fin r ⊕ Batch.Groups R) ≤ (2:ℕ)^(16*(2*wordWidth p)) := by
  have hq := (word_range p).1
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)] at hq
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 3+p+p ≤ 16*(2*wordWidth p)))
  have he := hc.groups_size
  rw [Fintype.card_fin] at he
  rw [Fintype.card_sum,Fintype.card_fin,pow_add,pow_add]
  rw [show (2:ℕ)^3 = 8 by decide]
  have h := (Nat.mul_le_mul hC hr)
  have ht : 1 ≤ 2^p := one_le_pow₀ (by decide)
  nlinarith


/-- The remaining circuit requirement concerns one finite signed average
at full batch size. In particular it need not supply normalized products
or any circuits for the smaller batches. -/
def SignedAt (α : ℝ) (C q r g l : ℕ) : Prop :=
  ∃ (R K Ω : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Ω) (_ : Nonempty Ω)
      (G H : Matrix (Batch.Groups R) (Fin r) ℤ) (E : Matrix K (Batch.Groups R) ℤ)
      (M : Ω → Matrix (Batch.Groups R) (Batch.Groups R) ℤ)
      (rows : Finset (Batch.Groups R) → Finset (Batch.Groups R))
      (f : Batch.Pair (2*q) → ℂ),
    Batch.Codes α C G H E ∧
    (∀ S, ∀ i ∈ rows S, i.2.1 = true) ∧
    (∀ y, f (0, y) = 1) ∧ (∀ b, ‖f b‖ ≤ 1) ∧
    (∀ b, ‖f b - 1‖ ≤ 1 / (2:ℝ)^(16*(2*q))) ∧
    ApproxBlock (Batch.batch (Batch.cutoff α r) G H M E rows (Batch.localGate f))
      g (1/(2:ℝ)^l)

def SignedBatches (α : ℝ) (C K G : ℕ) : Prop :=
  ∀ p l : ℕ, 16 ≤ p → K*(l+1) ≤ 2^p →
    SignedAt α C (wordWidth p) (2*(pairIndex p+1)) (G*2^p) l

def signedFactor (G : ℕ) := 303*G+800000

private theorem signed_cost {P G : ℕ} (hP : 64 ≤ P) (hl : l+5 ≤ P) :
    Twirl.finalCost (G*P) (l+5)+12*P ≤ signedFactor G * P := by
  unfold Twirl.finalCost signedFactor
  ring_nf
  omega

private theorem signed_precision {α : ℝ} {D : ℕ} (hα : 0 < α) (hD : 1 ≤ D*α)
    (hl : D*(l+5) ≤ q*r) : l+5 ≤ (2*q)*(Batch.cutoff α r+1) := by
  have ht : α * r ≤ (Batch.cutoff α r : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hl' : (D:ℝ) * (l+5:ℝ) ≤ q*r := by exact_mod_cast hl
  have hb : (l+5:ℝ) ≤ (2*q:ℝ)*((Batch.cutoff α r : ℝ)+1) := by
    calc
      _ ≤ (D:ℝ)*α*(l+5:ℝ) := le_mul_of_one_le_left (by positivity) hD
      _ = α * (D*(l+5:ℝ)) := by ring
      _ ≤ α * (q*r:ℝ) := mul_le_mul_of_nonneg_left hl' hα.le
      _ = (q:ℝ) * (α*r) := by ring
      _ ≤ _ := mul_le_mul (by linarith) ht (by positivity) (by positivity)
  exact_mod_cast hb

theorem phases_from_signed {α : ℝ} {C K G D : ℕ}
    (hα : 0 < α) (hD : 1 ≤ D*α) (hC : C ≤ D) (hCD : (C:ℝ) ≤ D*α)
    (h : SignedBatches α C K G) :
    PhaseBatches (2^D + 6*(K+D+1)) (signedFactor G) := by
  intro p l hp hl r hr
  have hd : 2^D ≤ 2^p := (Nat.le_mul_of_pos_right _ (by omega : 0 < l+1) :
    2^D + 6*(K+D+1) ≤ _).trans hl |>.trans' (by omega)
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have hq := (word_range p).1
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)] at hq
  have hsize : (C:ℝ) ≤ (2*wordWidth p : ℕ) * α :=
    hCD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show D ≤ 2*wordWidth p by omega)) hα.le)
  have hL : (K+D+1)*(l+6) ≤ 2^p := by
    calc
      _ ≤ (K+D+1)*(6*(l+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*(K+D+1)*(l+1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hl
  obtain ⟨R,J,Ω,ir,dr,ij,dj,io,no,U,V,E,M,rows,f,hc,hros,hzero,hf,hδ,hu⟩ :=
    h p (l+5) hp ((Nat.mul_le_mul_right _ (by omega : K ≤ K+D+1)).trans hL)
  have hcount : 2*(pairIndex p+1) ≤ 2^p :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < wordWidth p)).trans_eq (pack_size hp)
  have hcard := batch_room hc (le_trans hC (le_trans Nat.lt_two_pow_self.le hd)) hcount
  have hprecision : D*(l+5) ≤ wordWidth p * (2*(pairIndex p+1)) := by
    rw [pack_size hp]
    exact (Nat.mul_le_mul (by omega : D ≤ K+D+1) (by omega : l+5 ≤ l+6)).trans hL
  have hb := hc.products (by omega) hsize M rows hros f hzero hf hδ hcard
    (signed_precision hα hD hprecision) hu
  have hs := subset_products hr hb
  rw [pack_size hp] at hs
  exact hs.mono (signed_cost (by have := room hp;omega) (by ring_nf at hL;omega)) le_rfl

/-- Any positive fixed relative cutoff suffices. All losses in precision,
workspace and gate count are absorbed into constants independent of p. -/
theorem signed_suffices {α : ℝ} {C K G : ℕ} (hα : 0 < α) (h : SignedBatches α C K G) :
    ∃ k : ℕ, PhaseBatches k (signedFactor G) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (((C:ℝ)+1)/α)
  let D := d+C
  have he : (C:ℝ)+1 ≤ (D:ℝ)*α :=
    ((div_lt_iff₀ hα).mp hd).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ D by unfold D;omega)) hα.le)
  exact ⟨_, phases_from_signed (D := D) hα (by linarith) (by unfold D;omega) (by linarith) h⟩

end UnitaryQFT.Dyadic
