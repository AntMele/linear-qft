import HexagonV2.PassCost.Words

/-!
# Two uses of the same coherent test

In the superposition for the second pass the first index becomes a
target register. The second pass tests the entire first workspace.
-/

noncomputable section
namespace HexagonV2.PassCost
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase UnitaryQFT UnitaryQFT.Preprocessing

open HexagonV2.CheckCost HexagonV2.Boost
variable {A R W X : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype R] [DecidableEq R] [Reg R] [Fintype W] [DecidableEq W] [Reg W]
  [Fintype X] [DecidableEq X] [Reg X] {n l u v w : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {s t a b d g k q r C D M P : ℕ} {E : Matrix J I ℤ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


variable {T : Test (ListWord I s) W} {V : Sq (ListWord I s × R)}

def inner (H : Control) (C g u : ℕ) := passRate H C g (800+u) 5600

theorem first (H : Control) (hn : Limits (Fintype.card I*q) q)
    (hs : s ≤ 2*q) (hw : width R ≤ C*(Fintype.card I*q))
    (ht : Chosen T.unitary (g*(Fintype.card I*q)) (g*q))
    (hv : Builds V (u*(Fintype.card I*q)) (u*q)) :
    Chosen (fun z : Twice.Pair I s => Twice.first T (zeros R) V z.1 z.2)
      (inner H C g u*(Fintype.card I*q)) (inner H C g u*q) := by
  let L := ListWord I s
  exact one_pass (T:=T) (j:=fun x : L × L => x.1) H hn hw (ht.ignoreRight L)
    ((prepare hv hs hn.layers).ignoreRight L) ((row_sub I hs hn.layers).ignoreLeft L)

theorem superpose (H : Control) (hn : Limits (Fintype.card I*q) q)
    (hs : s ≤ 2*q) (hw : width R ≤ C*(Fintype.card I*q))
    (ht : Chosen T.unitary (g*(Fintype.card I*q)) (g*q))
    (hv : Builds V (u*(Fintype.card I*q)) (u*q)) :
    Chosen (Twice.superpose T (zeros R) V)
      ((18+inner H C g u)*(Fintype.card I*q)) ((18+inner H C g u)*q) := by
  let L := ListWord I s
  have hc := ((first H hn hs hw ht hv).control (Wiring.comm L L)).nest
  rw [add_mul,add_mul]
  exact (Chosen.fixed L ((plus_words I hs hn.layers).left (Space L R W))).seq hc

def enlarged (C D : ℕ) := C+D+3

omit [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W] in
theorem space_bound (hn : Limits (Fintype.card I*q) q) (hs : s ≤ 2*q)
    (hw : width R ≤ C*(Fintype.card I*q)) (hh : width W ≤ D*(Fintype.card I*q)) :
    width (Space (ListWord I s) R W) ≤ enlarged C D*(Fintype.card I*q) := by
  have h₁ := Nat.mul_le_mul_left (Fintype.card I) hs
  have h₂ := hn.size
  simp only [Space,ListWord,width_prod,width_array,width_word,width_bool,enlarged]
  ring_nf at h₁ h₂ hw hh ⊢
  omega

def outer (H : Control) (C D g u : ℕ) :=
  passRate H (enlarged C D) g (18+inner H C g u) 5600

theorem raw (H : Control) (hn : Limits (Fintype.card I*q) q) (hs : s ≤ 2*q)
    (hw : width R ≤ C*(Fintype.card I*q)) (hh : width W ≤ D*(Fintype.card I*q))
    (h₀ : T.start = zeros W)
    (ht : Chosen T.unitary (g*(Fintype.card I*q)) (g*q))
    (hv : Builds V (u*(Fintype.card I*q)) (u*q)) :
    Builds (Twice.raw T (zeros R) V)
      (outer H C D g u*(Fintype.card I*q)) (outer H C D g u*q) := by
  let L := ListWord I s
  have he : ready T (zeros R) = zeros (Space L R W) := by
    simp only [ready,Space,L,zeros_prod,words_zero,h₀,zeros_bool]
  have hc := one_pass (T:=T) (j:=fun x : L × L => x.2)
    H hn (space_bound hn hs hw hh) (ht.ignoreLeft L)
    ((superpose H hn hs hw ht hv).ignoreLeft L) ((row_sub I hs hn.layers).ignoreRight L)
  rw [← he] at hc
  exact hc

end HexagonV2.PassCost
