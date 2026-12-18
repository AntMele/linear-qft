import LinearQFT.Compiler.Reduction

/-! A sharper moment bound when only one measurement outcome calls for a correction. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

/-- The extra exponent can be different for different original outcomes. -/
def Weighted (S : Bank) (F : Process A B) (g : ℕ) (u : F.Outcome → ℕ) :=
  ∀ s t, ∃ a : Refinement S F, Valid a s t g 1 ∧
    ∀ i, Moment (a.mass i) (a.value i) ((4:ℝ)^(u i) * S.value s t)

theorem Sim.weighted (h : Sim S F g 1) : Weighted S F g (fun _ => 1) := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  exact ⟨a,ha,ha.moment⟩

theorem Sim.choose {H : F.Outcome → Process B C} {p : F.Outcome → ℕ}
    (h : Sim S F g 0) (u : ∀ i, Sim S (H i) k (p i)) (hp : ∀ i, p i ≤ 1) :
    Weighted S (F.bind H) (g+k) (fun i => p i.1) := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  choose b hb using fun (i : F.Outcome) (j : a.J i) => u i (a.next i j) (a.left i j)
  refine ⟨a.bind b,ha.bind (b := b) (m := 1) (fun i j => (hb i j).mono le_rfl (hp i)),?_⟩
  rintro ⟨i,l⟩
  have hh := (ha.moment i).bind (J := fun j => (b i j).J l)
    (u := fun j => (b i j).mass l) (z := fun j => (b i j).value l)
    (b := (4:ℝ)^(p i)) (fun j => (hb i j).moment l) (one_le_pow₀ (by norm_num))
  unfold Refinement.mass Refinement.value at *
  simpa only [Refinement.bind,norm_mul,mul_pow,pow_zero,one_mul] using hh

theorem Moment.average {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {u : I → ℝ} {w v : ∀ i, J i → ℝ} {c : I → ℝ} {a L : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (h : ∀ i, Moment (w i) (v i) (c i)) (ha : 1 ≤ a)
    (hl : a * (∑ i, u i * c i) ≤ L) :
    Moment (fun p : Σ i, J i => u p.1 * w p.1 p.2)
      (fun p => a * v p.1 p.2) L := by
  have hm : Moment u c (∑ i, u i * c i) :=
    ⟨hu,hs.le,by rw [hs,sub_self,zero_add]⟩
  apply Moment.mono (Moment.bind hm (J := J) (u := w) (z := fun i j => a*v i j) _ ha) hl
  intro i
  refine ⟨(h i).nonneg,(h i).total,?_⟩
  have e : ∑ j, w i j * (a*v i j) = a * ∑ j, w i j * v i j := by
    simp only [mul_sum,mul_left_comm]
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left (h i).bound (le_trans zero_le_one ha),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (h i).total)]

end LinearQFT.Compiler
