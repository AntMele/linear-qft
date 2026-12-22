import HexagonV2.Transport.Up

/-!
# Moving halved counts and retaining the originals

Every nonzero original count is charged. The check forces all ports
off for multiplicity one, even though its raw payload is nonzero.
The transfer can therefore use the guessed ports immediately.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open Replicate (pairs)

def downPayload (z : Source m p A) : Fin m → Word p × A := fun i =>
  (pairs (z.1 i),z.2 i)

def downMarks (x : Counts m p) := (live x,paired x)

theorem down_payload_cost (m p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (downPayload (m:=m) (p:=p) (A:=A)) (10*m*(p+width A)) 9 := by
  have hh := ((((pairs_pick p).compute).rows (Fin m)).tensor
    (Computes.copy (Fin m → A))).output (split_layout _ _ _).symm
  simp only [Fintype.card_fin,width_word,width_array] at hh
  exact hh.mono (by ring_nf; omega) (by omega)

theorem down_marks_cost (ht : Threshold a) (m p : ℕ) :
    Computes (downMarks (m:=m) (p:=p)) (2*a*m*(p+1)) (2*a*(Nat.clog 2 p+1)) := by
  have hh := ((ht p 1).rows (Fin m)).fork ((ht p 2).rows (Fin m))
  simp only [Fintype.card_fin,fans] at hh
  exact hh.mono (by ring_nf; omega) (by ring_nf; omega)

namespace Board
variable (G : Board m n k d b)

def descend (p : ℕ) (A : Type) [Reg A] :
    Script (Source m p A) (Source n p A) (Pins m d) :=
  G.pulse downPayload Prod.fst downMarks (splitRows (Fin n) (Word p) A)

omit [Fintype A] [DecidableEq A] in
theorem descend_answers (x : Counts m p) (y : Fin m → A) (hy : Blank (live x) y) :
    (G.descend p A).Answers (x,y)
      (lower x (G.link (paired x)),(rows (G.link (paired x)) y).2)
      (charge d (live x)) (wires G.port (k+1) (paired x)) := by
  have hb (i) (hi : live x i = false) : downPayload (x,y) i = zeros (Word p × A) := by
    have hh : ¬ 1 ≤ (x i).val := of_decide_eq_false hi
    have ht := hy i hi
    simp [downPayload,pairs,show (x i).val = 0 by omega,ht]
  have he : splitRows (Fin n) (Word p) A
      (rows (G.link (paired x)) (downPayload (x,y))).2 =
      (lower x (G.link (paired x)),(rows (G.link (paired x)) y).2) := by
    apply Prod.ext <;> funext j <;> cases hj : G.link (paired x) j <;>
      simp [splitRows,rows,hj,lower,pairsOf,downPayload]
  rw [← he]
  exact G.pulse_answers _ _ _ _ _ _ _ rfl hb

theorem descend_cost (hc : Layers d b c) (ht : Threshold a) (p : ℕ)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] {L : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) :
    (G.descend p A).One L k (p+width A) (allot c d (500+2*a)) := by
  have hh := (Pick.fst (Counts m p) (Fin m → A)).compute
  have ho := (Computes.copy (Fin n → Word p × A)).output (split_layout _ _ _)
  simp only [Counts,width_array,width_word,Fintype.card_fin] at hh
  simp only [width_array,width_prod,width_word,Fintype.card_fin] at ho
  refine G.one hc (down_payload_cost m p A) hh (down_marks_cost ht m p) ho
    (by omega) hn (by rw [width_prod,width_word]; omega) ?_ (by omega) ?_
  · have h₁ := Nat.mul_le_mul_right (p+width A) hm
    have h₂ := Nat.mul_le_mul_right p hm
    have h₃ := Nat.mul_le_mul_right (p+1) (Nat.mul_le_mul_left (2*a) hm)
    have h₄ := Nat.mul_le_mul_right (p+width A) hn
    ring_nf at h₁ h₂ h₃ h₄ ⊢
    omega
  · exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right
      (Nat.clog_mono_right 2 (Nat.le_add_right p _)) _)

def down (p : ℕ) (A : Type) [Reg A] :
    Script (Source m p A) (Source n p A × Source m p A) (Pins m d) :=
  ((G.descend p A).carry (Source m p A)).pre (fun x => (x,x))

omit [Fintype A] [DecidableEq A] in
theorem down_answers (x : Counts m p) (y : Fin m → A) (hy : Blank (live x) y) :
    (G.down p A).Answers (x,y)
      ((lower x (G.link (paired x)),(rows (G.link (paired x)) y).2),x,y)
      (charge d (live x)) (wires G.port (k+1) (paired x)) :=
  (G.descend_answers x y hy).carry (x,y)

end Board

def single (c d a : ℕ) := allot c d (500+2*a) + 9 + 10*(d+30) + 9

theorem Board.down_cost (G : Board m n k d b) (hc : Layers d b c) (ht : Threshold a) (p : ℕ)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] {L : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) :
    (G.down p A).One L k (p+width A) (single c d a) := by
  have he : width (Source m p A) ≤ L*(p+width A+1) := by
    rw [source_width]
    exact Nat.mul_le_mul hm (by omega)
  have hc' := (G.descend_cost hc ht p A hm hn).carry (Source m p A) he
  have hh := Computes.copy (Source m p A)
  refine hc'.pre (z:=d+30) (hh.fork hh) ?_ ?_ (by omega)
  · change width (Wide m d (Word p × A)) ≤ _
    rw [wide_width,width_prod,width_word]
    have hw := Nat.mul_le_mul_right (d*(p+width A)) hm
    ring_nf at hw ⊢
    omega
  · ring_nf at he ⊢
    omega

end HexagonV2.Transport
