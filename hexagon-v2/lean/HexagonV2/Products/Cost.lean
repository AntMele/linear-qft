import HexagonV2.Products.Terms
import HexagonV2.Mean.Diagonal

/-!
# A phase and rejection test on all slots

A separate diagonal on each slot suffices. Tensoring these tests adds
their widths and gate counts while preserving their depth.
-/

noncomputable section
namespace HexagonV2.Mean.Diag
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical

theorem rows {A : Type} [Fintype A] [DecidableEq A] [Reg A] {f : A → ℂ}
    {g d : ℕ} (h : Diag f g d) (I : Type) [Fintype I] [DecidableEq I] :
    Diag (fun x : I → A => ∏ i, f (x i)) (Fintype.card I*g) d := by
  unfold Diag at *
  convert h.copies I using 1
  ext x y
  by_cases e : x=y
  · subst y
    simp [LinearQFT.parallel]
  · have hh : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact e (funext hh)
    obtain ⟨i,hi⟩ := hh
    simp only [diagonal_apply, if_neg e, LinearQFT.parallel, of_apply]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

end HexagonV2.Mean.Diag

namespace HexagonV2.Ports
open HexagonV2.Mean

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem dots_cost {c : ℕ} (hc : FieldCost c) :
    ∃ a : ℕ, ∀ {p q t g D u h n : ℕ}, 16 ≤ p → t+128*p ≤ q → q*(g+1)=2^p →
      (∃ j, q = 2^j) → q ∣ 2^D → D+2 ≤ p → p+5 ≤ u → u ≤ 2*p → h ≤ p →
      Diag (dots (n:=n) (H:=2^h) (p:=p) q t g D)
        (a*(n*2^h*(p+1))) (a*(p+1)) := by
  refine ⟨290*c+243,?_⟩
  intro p q t g D u h n hp hqt hq he hd hD hu hu' hh
  obtain ⟨hf,_,hg,_⟩ := hc (n:=n) hp hqt hq he hd hD hu hu' hh
  have hw := (((Diag.flag.pre hg).rows (Fin (2^h))).rows (Fin n)).pre hf
  apply hw.mono
  · simp only [Fintype.card_fin]
    ring_nf
    omega
  · ring_nf
    omega

end HexagonV2.Ports
