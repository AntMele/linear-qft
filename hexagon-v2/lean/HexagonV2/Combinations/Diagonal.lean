import HexagonV2.Combinations.Representation
import HexagonV2.Products.Cost
import HexagonV2.Routed.Masks

/-!
# Size and depth of the two diagonal tests

The labels and tables are classical reversible computations.
We apply the diagonal once their flags are ready and then undo
these computations, including their temporary registers.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 620000
set_option maxHeartbeats 2400000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}

open HexagonV2.Lookup HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)

variable (T : HexagonV2.Degrees.Sampler m p a)
  (R : Replicator m n p k c)
  (K : Checker n p (2^h) r)
  (L : BatchReader n h k (D+2) u e)
  (F : ∀ S, Bank S p q t g m D u b)


open HexagonV2.Mean

def conjunction (v : Bool × Bool × Bool) := v.1 && v.2.1 && v.2.2

def zeroIfFalse (b : Bool) : ℂ := if b then 1 else 0

def OutputCost (c : ℕ) :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] [Reg A] {f : A → Bool} {a b : ℕ},
    Computes f a b → Diag (fun v => zeroIfFalse (f v)) (19*a+c) (8*b+c)

theorem output_cost : ∃ c, OutputCost c := by
  obtain ⟨k,hk⟩ := Local.of_fun (fun x : Bool => !x)
  refine ⟨19*k+9,?_⟩
  intro A _ _ _ f a b hh
  have ht := (hh.seq hk).flag_test (fun v => f v = true) (fun v => by simp)
  exact ht.mono (by ring_nf; omega) (by ring_nf; omega)

theorem test_diagonals {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ : ℕ}
    (ht : ∀ S, Computes (test T R K L F S) a₁ b₁)
    (hv : Computes (validDraw T R K L q) a₂ b₂)
    (hr : Computes (records T R K L) a₂ b₂)
    (hd : Diag (dots (n:=n) (H:=2^h) (p:=p) q t g D) a₃ b₃)
    (hc : Computes conjunction a₄ a₄) (ho : OutputCost a₅) :
    Diag (before T R K L F)
      (19*(a₂+(a₁+a₁)+a₄)+a₅+(145*a₂+a₃))
      (8*(b₂+(b₁+b₁)+a₄)+a₅+(64*b₂+72+b₃)) ∧
    Diag (after T R K L F) (19*a₁+a₅) (8*b₁+a₅) := by
  have hi := ((hv.onSecond (Correction.Data q g)).fork ((ht .low).fork (ht .digit))).seq hc
  refine ⟨?_, ho (ht .high)⟩
  have hs := (ho hi).product ((hd.pre hr).onSecond (Correction.Data q g))
  apply hs.changeBy
  intro v
  change zeroIfFalse (inputTest T R K L F v) * _ = _
  unfold zeroIfFalse before
  split <;> simp

end HexagonV2.Ports
