import HexagonV2.CheckCost.Budget
import HexagonV2.Boost.Normalize

/-!
# Cost of one pass

The check, the shift and the preparation may depend on different
parts of the same index. The test for returning the scratch register
to zero acts on the entire register at once.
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


theorem rearrange_layout (A R W : Type) [Reg A] [Reg R] [Reg W] :
    Wiring (rearrange A R W) := by
  rintro (((i|i)|i)|i)
  · exact ⟨Sum.inl (Sum.inl i),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i),fun _ => rfl⟩

def clearRate (H : Control) (c : ℕ) := 18*((H.M+18)*(c+3))+9

theorem flag (H : Control) (hn : Limits n q) (hw : width R ≤ C*n)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Builds (perm (mark (fun z : A × R => decide (z.2 = zeros R))))
      (clearRate H C*n) (clearRate H C*q) := by
  have hh := ((marked_cost H.tests R).onSecond A).flag.builds
  have h₁ := Nat.mul_le_mul_left (H.M+18) (hn.incr hw)
  have h₂ := Nat.mul_le_mul_left (H.M+18) (hn.clog hw)
  have h₃ := hn.size
  have h₄ := hn.layers
  apply hh.mono <;> unfold clearRate <;> ring_nf at h₁ h₂ ⊢ <;> omega

theorem clean (H : Control) (hn : Limits n q) (hw : width R ≤ C*n)
    {G : X → Sq (A × W)} (hg : Chosen G (g*n) (g*q)) :
    Chosen (fun x => Twice.clean (G x) (zeros R))
      ((clearRate H C+g)*n) ((clearRate H C+g)*q) := by
  have hm := Chosen.fixed X (flag H hn hw (A × W))
  rw [add_mul,add_mul]
  exact (hm.seq ((hg.left R).left Bool)).reindex (rearrange_layout A R W)

def passRate (H : Control) (C g u v : ℕ) :=
  (u+v)+(clearRate H C+g+7*u)

theorem one_pass (H : Control) (hn : Limits n q) (hw : width R ≤ C*n)
    {T : Test A W} {V : X → Sq (A × R)} {S : X → Sq A} {j : X → A}
    (ht : Chosen (fun x => T.unitary (j x)) (g*n) (g*q))
    (hv : Chosen V (u*n) (u*q)) (hs : Chosen S (v*n) (v*q)) :
    Chosen (fun x => Twice.pass T (zeros R) (V x) (S x) (j x))
      (passRate H C g u v*n) (passRate H C g u v*q) := by
  have hp := (hv.seq (hs.left R)).left (W × Bool)
  have hc := clean H hn hw ht
  have he := hp.seq (hc.seq (hv.adj.left (W × Bool)))
  apply he.mono <;> unfold passRate <;> ring_nf <;> omega

end HexagonV2.PassCost
