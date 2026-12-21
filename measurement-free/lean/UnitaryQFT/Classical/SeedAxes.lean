import UnitaryQFT.Classical.SeedRun

/-! At the word width B = 2q, the two axes must have exact value one.
We overwrite them only after the last table update. -/
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT Exact.Run
variable {n s b d : ℕ}

def axisCell (A : Exact.Data s) (d : ℕ) (x y : Word s) : Exact.Coeff :=
  if x = 0 ∨ y = 0 then Exact.Coeff.one.scale d else A x y

theorem axisCell_val (A : Exact.Data s) (d : ℕ) (x y : Word s) :
    (axisCell A d x y).val d = if x = 0 ∨ y = 0 then 1 else (A x y).val d := by
  unfold axisCell
  split
  · simpa only [zero_add,Exact.Coeff.val_one] using Exact.Coeff.val_scale Exact.Coeff.one 0 d
  · rfl

theorem axisCell_fits {A : Exact.Data s} (h : Exact.Fits A d b) :
    Exact.Fits (axisCell A d) d b := by
  refine ⟨h.pos,h.width,h.den,?_⟩
  intro x y
  unfold axisCell
  split
  · exact (Exact.Coeff.small_one.scale d).mono (by simpa using h.den)
  · exact h.num x y

/-- Charge a full traversal for the final copy, with two zero tests,
an aligned constant, two memory accesses and index arithmetic. -/
def finish (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    Charged (Exact.Data (subword (exponent C) p) × ℕ) :=
  let R := generate C p gs j
  let L := 32^j * precision C p + 2
  let V := store fun x y => ⟨axisCell R.out.1 R.out.2 x y,128*L⟩
  ⟨(V.out,R.out.2),R.cost+V.cost⟩

theorem finish_out (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    (finish C p gs j).out =
      (axisCell (generate C p gs j).out.1 (generate C p gs j).out.2,
        (generate C p gs j).out.2) := by
  simp only [finish,store_out]

theorem finish_cost (C p : ℕ) (gs : List (Gate n)) (j : ℕ) :
    (finish C p gs j).cost ≤ 3*(generate C p gs j).cost := by
  simp only [finish,generate_cost,totalCost]
  rw [store_cost _ (c:=128*(32^j * precision C p+2)) (fun _ _ => rfl)]
  have h : (2^subword (exponent C) p)^2 * (128*(32^j*precision C p+2)) ≤
      2*Exact.work (subword (exponent C) p) (precision C p) j := by
    simp only [Exact.work,Exact.Fee.plus,Exact.Fee.read]
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- The subword is even, divides q and has at most P^(1/10) possible
values. All tabulation and refinement together cost O(P) bit operations
once the short circuit is available. -/
theorem word_tables :
    ∃ C j K : ℕ, ∀ {p : ℕ}, 16*divisor (exponent C) ≤ p+1 →
      let s := subword (exponent C) p
      let q := Dyadic.wordWidth p
      2 ∣ s ∧ s ∣ q ∧ (2^s)^10 ≤ 2^p ∧
      ∃ n : ℕ, 2*s ≤ n ∧ n ≤ C*s ∧ ∃ gs : List (Gate n), gs.length ≤ C*s ∧
      let R := finish C p gs j
      let F := Exact.value R.out.1 R.out.2
      R.cost ≤ K*2^p ∧ Exact.Fits R.out.1 R.out.2 (32^j * precision C p) ∧
      (∀ x, F x 0 = 1 ∧ F 0 x = 1) ∧
      ∀ x y, ‖F x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*(2*q)) := by
  obtain ⟨C,h⟩ := seed_tables
  obtain ⟨j,K,hK⟩ := h 1024
  refine ⟨C,j,3*K,?_⟩
  intro p hp s q
  have hp' : 2*divisor (exponent C) ≤ p+1 := by omega
  obtain ⟨hs,hq,_⟩ := subword_packing hp'
  have hb : 2*q ≤ 1024*(p+1) := by have := (Dyadic.word_range p).2; unfold q; omega
  obtain ⟨n,hn,hn',gs,hl,hcost,hfits,he⟩ := hK hp hb
  refine ⟨hs,hq,(simulation_exponents hp').2,n,hn,hn',gs,hl,?_⟩
  dsimp only
  rw [finish_out]
  refine ⟨(finish_cost _ _ _ _).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hcost),
    axisCell_fits hfits,?_,?_⟩
  · intro x
    simp [Exact.value,axisCell_val]
  · intro x y
    simp only [Exact.value,axisCell_val]
    split
    · next h0 =>
      rcases h0 with rfl|rfl <;> simp
    · exact he x y

end UnitaryQFT.Preprocessing.Seed
