import UnitaryQFT.TCount.Integer
import UnitaryQFT.TCount.Overlap

/-! A two-Pauli precision test. The gap applies to the probability of
failing any rank-one test inside the positive eigenspace. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open Precision (t D D' D_eval D'_eval D_pos D'_pos Scaled)

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]

omit [DecidableEq A] in
theorem trivial_len {v : Ket A} (h : len v = 0) : v = 0 := by
  unfold len at h
  have he := norm_eq_zero.mp h
  exact congrArg (WithLp.ofLp) he

namespace Frame
variable {F : Frame A J} {i j : J}

structure Anti (F : Frame A J) (i j : J) : Prop where
  cancel : F.op i * F.op j = -(F.op j * F.op i)

def observable (F : Frame A J) (i j : J) (c : ℝ) : Sq A := F.op i + (c:ℂ) • F.op j
def reading (F : Frame A J) (i j : J) (c : ℝ) (v : Ket A) : ℝ := F.r v i + c * F.r v j

theorem reading_cast (c : ℝ) (v : Ket A) :
    (F.reading i j c v : ℂ) = ev (F.observable i j c) v := by
  simp only [reading,observable,ev_add,ev_smul,Complex.ofReal_add,Complex.ofReal_mul,F.cr]

theorem obs_herm (c : ℝ) : (F.observable i j c)ᴴ = F.observable i j c := by
  simp [observable,F.herm]

theorem Anti.obs_sq (h : Anti F i j) {c d : ℝ} (hd : 1 + c^2 = d) :
    (F.observable i j c)ᴴ * F.observable i j c = (d:ℂ) • (1 : Sq A) := by
  have hx : F.op i * F.op i = 1 := by simpa [F.herm] using F.iso i
  have hy : F.op j * F.op j = 1 := by simpa [F.herm] using F.iso j
  rw [obs_herm,observable,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hx,hy,h.cancel,
    smul_neg,smul_smul,← hd,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
    add_smul,one_smul,sq]
  abel

theorem Anti.bound (h : Anti F i j) {c d : ℝ} (hd : 1 + c^2 = d) (v : Ket A) :
    F.reading i j c v ^2 ≤ d*(len v ^2)^2 := by
  have he : len (F.observable i j c *ᵥ v) ^ 2 = d * len v ^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
    rw [← ev_one,ev_pull,Matrix.mul_one,h.obs_sq hd,ev_smul,ev_one]
  have hb : |F.reading i j c v| ≤ len v * len (F.observable i j c *ᵥ v) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,reading_cast]
    exact cauchy _ _
  have := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,he] at this
  linarith

theorem Anti.length (h : Anti F i j) {c d : ℝ} (hd : 1 + c^2 = d)
    {r : ℝ} (hr : r^2 = d) (v : Ket A) :
    len ((r:ℂ) • v + F.observable i j c *ᵥ v) ^ 2 =
      2*d*len v^2 + 2*r*F.reading i j c v := by
  apply Complex.ofReal_injective
  push_cast
  rw [len_sq_complex,star_add,star_smul,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,
    ← len_sq_complex,Complex.star_def,Complex.conj_ofReal,star_mulVec,← dotProduct_mulVec,
    ← dotProduct_mulVec,mulVec_mulVec,h.obs_sq hd,smul_mulVec,one_mulVec,dotProduct_smul,
    ← len_sq_complex,obs_herm,reading_cast,ev]
  have hc : (r:ℂ)^2 = d := by exact_mod_cast hr
  simp only [smul_eq_mul]
  linear_combination (len v:ℂ)^2 * hc

theorem Anti.target (h : Anti F i j) {c d : ℝ} (hd : 1 + c^2 = d)
    (hdp : 0 < d) {u : Ket A} (hu : len u = 1) (he : F.reading i j c u = Real.sqrt d)
    (v : Ket A) :
    d * (len v ^2)^2 - (F.reading i j c v)^2 ≤
      4*d*len v^2*(len v^2-hits u v) := by
  let r := Real.sqrt d
  have hr : r^2 = d := Real.sq_sqrt hdp.le
  have hv : F.observable i j c *ᵥ u = (r:ℂ) • u := by
    have hz := h.length hd (r:=-r) (by rw [neg_sq,hr]) u
    rw [hu,he,Complex.ofReal_neg,neg_smul] at hz
    have hzero : (-(r:ℂ)) • u + F.observable i j c *ᵥ u = 0 := by
      apply trivial_len
      rw [neg_smul]; change _ = 2*d*1^2 + 2*(-r)*r at hz; nlinarith
    rw [neg_smul,neg_add_eq_zero] at hzero
    exact hzero.symm
  have hi : star u ⬝ᵥ ((r:ℂ) • v + F.observable i j c *ᵥ v) =
      2*r*(star u ⬝ᵥ v) := by
    have e : star u ⬝ᵥ (F.observable i j c *ᵥ v) = (r:ℂ) * (star u ⬝ᵥ v) := by
      rw [dotProduct_mulVec,← obs_herm,← star_mulVec,hv,star_smul,smul_dotProduct,
        Complex.star_def,Complex.conj_ofReal]; rfl
    rw [dotProduct_add,e,dotProduct_smul,smul_eq_mul]; ring
  have ht := hit_bound hu ((r:ℂ) • v + F.observable i j c *ᵥ v)
  rw [hits,hi,norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,hr,h.length hd hr] at ht
  norm_num at ht
  change (4:ℝ) * d * hits u v ≤ _ at ht
  have hsq := sq_nonneg (F.reading i j c v - r * len v ^ 2)
  rw [sub_sq, mul_pow,hr] at hsq
  nlinarith only [hsq,mul_le_mul_of_nonneg_left ht (sq_nonneg (len v))]

private theorem scaled_reading {k : ℕ} {v w : Ket A} {s : ℝ}
    (h : ∀ l, Scaled k (ev (F.op l) v / s) (ev (F.op l) w / s)) :
    Scaled k ((F.reading i j (t-1) v / s : ℝ) : ℂ)
      ((F.reading i j (-t-1) w / s : ℝ) : ℂ) := by
  push_cast
  rw [reading_cast,reading_cast,observable,observable,ev_add,ev_add,ev_smul,ev_smul]
  push_cast
  convert (h i).add ((h j).root.sub (h j)) using 1 <;> unfold Precision.rt <;> ring

private theorem scale_bound {v : Ket A} {d c s : ℝ} (h : Anti F i j)
    (hd : 1 + c^2 = d) : (F.reading i j c v / s)^2 ≤ d*(len v^2/s)^2 := by
  rw [div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.bound hd v) (sq_nonneg _)

theorem Anti.precision {k : ℕ} {u v : Ket A} (h : Anti F i j) (hv : F.Prepared k v)
    (hu : len u = 1) (he : F.reading i j (t-1) u = Real.sqrt D) :
    len v^2 / (32*2^(6*k)) ≤ len v^2 - hits u v := by
  by_cases hz : len v = 0
  · have := hit_bound hu v
    rw [hz] at this ⊢
    simpa using this
  obtain ⟨s,w,hs,h1,h2,h3⟩ := hv.arithmetic
  have hp : Scaled k ((len v^2/s:ℝ):ℂ) ((len w^2/s:ℝ):ℂ) := by
    simpa only [one,ev_one,Complex.ofReal_div,Complex.ofReal_pow] using h3 F.ident
  have hh := h.target D_eval D_pos hu he v
  let q := (len v^2-hits u v)/len v^2
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (hit_bound hu v)) (sq_nonneg _)
  have he' : D*(len v^2/s)^2 - (F.reading i j (t-1) v / s)^2 ≤
      4*D*(len v^2/s)^2*q := by
    unfold q
    field_simp
    linarith only [hh]
  have hg := precision_gap hp (scaled_reading (i:=i) (j:=j) h3)
    (by positivity) ((div_le_iff₀ hs).mpr h1)
    (by positivity) ((div_le_iff₀ hs).mpr h2)
    (scale_bound h D_eval) (scale_bound h D'_eval) hq he'
  unfold q at hg
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm (32 * _)] at hg
  exact (div_le_iff₀ (by positivity)).mpr hg
end Frame
