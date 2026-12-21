import UnitaryQFT.Recenter.Budget

/-! Classical generation of the coefficient table in Appendix M.
One update reads two entries of the preceding row and writes a
complex product and sum. Its trial budget includes four integer
multiplications, two shifts and the additions, reads and writes. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

open Small

def pass (w : ℕ) (a : Poly s) (z : Gaussian) (k : ℕ) : ℕ → ℕ → Charged Row
  | _,0 => ⟨fun _ => Gaussian.ofInt 0,0⟩
  | i,n+1 =>
    let r := pass w a z k (i+1) n
    ⟨write (n+1) (update (a i) z k n r.out), r.cost+(n+1)*(12*trial w)⟩

theorem pass_eq (w : ℕ) (a : Poly s) (z : Gaussian) (k i n : ℕ) :
    (pass w a z k i n).out = rows a z k i n := by
  induction n generalizing i <;> simp [pass,rows, *]

theorem pass_budget (w : ℕ) (a : Poly s) (z : Gaussian) (k i n : ℕ) :
    (pass w a z k i n).cost ≤ n^2*(12*trial w) := by
  induction n generalizing i with
  | zero => simp [pass]
  | succ n ih =>
    rw [pass]
    refine (Nat.add_le_add_right (ih _) _).trans ?_
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (by nlinarith)

def prepare (a : Poly s) (d p : ℕ) : Charged Row :=
  let w := width s d p
  let z := root s (128*p)
  let r := pass w a z.out (centerBits s p) 0 (2^s)
  ⟨format s d p r.out, z.cost + r.cost + 2^s*(4*trial w)⟩

theorem prepare_eq (a : Poly s) (d p : ℕ) :
    (prepare a d p).out = table a d p := by
  simp only [prepare,table,dyadic,root_eq,pass_eq]

private theorem work (a : Poly s) (d p : ℕ) :
    (prepare a d p).cost ≤ (root s (128*p)).cost + (2^s)^2*(16*trial (width s d p)) := by
  unfold prepare
  dsimp only
  rw [add_assoc]
  refine Nat.add_le_add_left ((Nat.add_le_add_right (pass_budget ..) _).trans ?_) _
  have hx : 2^s ≤ (2^s)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _).trans_eq (by ring)

theorem budget (v : ℕ) :
    ∃ K : ℕ, ∀ {s d p : ℕ} {a : Poly s}, Ready p v a d →
      (prepare a d p).cost ≤ K*2^p := by
  obtain ⟨A,hA⟩ := short 4 4 (by decide)
  refine ⟨8704*(v+340)^4*A,fun {s d p} {a} h => ?_⟩
  let L := (v+340)*(p+1)
  have hl : 1 ≤ L := by unfold L; exact Nat.mul_pos (by omega) (by omega)
  have hs : s+1 ≤ L := by have := order h; unfold L; nlinarith
  have hb : Root.bits s (128*p)+4 ≤ L := by
    have := order h
    unfold Root.bits L
    nlinarith
  have hz : (root s (128*p)).cost ≤ 512*L^4 := by
    refine (root_bound ..).trans ?_
    calc
      _ ≤ L*L*(512*L^2) := by gcongr
      _ = _ := by ring
  have hw := (trial_bound (width s d p) (by have := lower s d p; omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper h) 2))
  refine (work a d p).trans ?_
  calc
    _ ≤ 512*L^4*(2^s)^4 + (2^s)^2*(16*(512*(L*2^s)^2)) :=
      Nat.add_le_add (hz.trans (Nat.le_mul_of_pos_right _ (by positivity)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
    _ = 512*L^4*(2^s)^4 + 8192*L^2*(2^s)^4 := by ring
    _ ≤ 512*L^4*(2^s)^4 + 8192*L^4*(2^s)^4 := by exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hl (by decide : 2 ≤ 4)))) _
    _ = 8704*(v+340)^4*((2^s)^4*(p+1)^4) := by unfold L; ring
    _ ≤ _ := by rw [mul_assoc (8704*_)]; exact Nat.mul_le_mul_left _ (hA (order h))

end UnitaryQFT.Preprocessing.Calibration.Recenter
