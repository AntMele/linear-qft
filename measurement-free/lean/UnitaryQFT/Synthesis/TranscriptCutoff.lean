import UnitaryQFT.Synthesis.SeedVoting
import UnitaryQFT.Product.ResidualFirst
import UnitaryQFT.Encoding.Population

/-! Reject a transcript when the recovered signs exceed the cutoff.
The real threshold is a circuit parameter. Its integer part suffices
since every sign contributes either zero or one. -/
noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT LinearQFT.Circuit Finset
open Encoding hiding Bits
open scoped Classical

variable {k C m g : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  (F : Seed.Family k C R)

def reject (L : ℝ) (s : Planes R m) := decide (L < weight (F.guess s))

theorem reject_eq (L : ℝ) (x : Planes R m) :
    reject F L x = false ↔ x ∈ Product.Mask.transcripts F m L := by
  simp [reject,Product.Mask.transcripts]

theorem threshold (I : Type) [Fintype I] [DecidableEq I] {d : ℕ}
    (hd : Fintype.card I < 2^d) (hq : d ≤ 2*Fintype.card I+2)
    (hc : Computes (fun x : I → Bool =>
      ((∑ i, if x i then (1:ℕ) else 0 : ℕ) : Word d)) (10000*(Fintype.card I+1)))
    (L : ℝ) (hl : 0 ≤ L) :
    Computes (fun x : I → Bool => decide (L < ∑ i, if x i then (1:ℝ) else 0))
      (11000*(Fintype.card I+1)) := by
  let c := min ⌊L⌋₊ (Fintype.card I)
  have he := hc.seq (Voting.Sort.less_cost (Projection.const (c : Word d))
    (Projection.self (Word d)))
  convert he.mono (by omega : _ ≤ 11000*(Fintype.card I+1)) using 1
  funext x
  let n := ∑ i, if x i then (1:ℕ) else 0
  have hn : n ≤ Fintype.card I := by
    have h : ∀ i, (if x i then (1:ℕ) else 0) ≤ 1 := by intro i; split <;> decide
    simpa [n] using sum_le_sum (s:=univ) (fun i _ => h i)
  have h₁ : c < 2^d := (min_le_right _ _).trans_lt hd
  have h₂ : (n:ℝ) = ∑ i, if x i then (1:ℝ) else 0 := by simp [n]
  rw [← h₂]
  change decide (L < (n:ℝ)) = decide ((c:Word d).val < (n:Word d).val)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt (hn.trans_lt hd)]
  simp [c,Nat.floor_lt hl,not_lt.mpr hn]

theorem reject_cost (hr : Fintype.card R ≤ 4*k) (hc : Computes F.candidate (g*k))
    (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L) :
    Computes (reject F (m:=m) L) ((g+66000)*k*m) := by
  let I := Fin m × (Fin k ⊕ R)
  obtain ⟨d,hq,hd,hb⟩ := population I
  have ht := threshold I hd hq hb L hl
  have hp : Projection (fun z : Planes (Fin k ⊕ R) m => fun i : I => z i.1 i.2) := by
    rintro ⟨⟨j,l⟩,u⟩
    exact .inr ⟨(j,l,u),fun _ => rfl⟩
  have ha : Computes (F.guess (m:=m)) (Fintype.card (Fin m)*(g*k)) := by
    refine Computes.assemble (fun j => ?_)
    exact hc.pre (show Projection (fun z : Planes R m => z j) from
      fun i => .inr ⟨(j,i),fun _ => rfl⟩)
  have hsize : Fintype.card (Fin m)*(g*k) + 11000*(Fintype.card I+1) ≤ (g+66000)*k*m := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin]
    have hkm := Nat.mul_pos F.positive hm
    nlinarith only [hkm,Nat.mul_le_mul_left m hr]
  convert ((ha.map hp).seq ht).mono hsize using 1
  funext x
  simp only [reject,weight,I,Fintype.sum_prod_type]

theorem reject_gates (hr : Fintype.card R ≤ 4*k) (hc : Computes F.candidate (g*k))
    (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L) :
    let b := (67400+g)*k*m
    Alphabet (move (write (reject F (m:=m) L))) (9*b) (9*b) := by
  have ha := copy_compute (reject_cost F hr hc hm L hl)
  rw [width_bool] at ha
  have h : 1 + (g+66000)*k*m ≤ (67400+g)*k*m := by nlinarith only [Nat.mul_pos F.positive hm]
  exact (Alphabet.of_gates ha).mono (Nat.mul_le_mul_left 9 h) (by omega)

end UnitaryQFT.Seed
