import HexagonV2.Switch.Joint

/-!
# Controlled and ordinary lists from the same construction

The error parameter is given in bits. The parallel circuits include the
fanout and uncomputation of the control. The successive circuits use the
same block on shorter registers.
-/

noncomputable section
namespace HexagonV2.Switch
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Schedule
open scoped Matrix.Norms.L2Operator
variable {A B C I : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] {c n N a d g k q : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Frame

def Printed (c n m : ℕ) {A : Type} [Fintype A] [DecidableEq A] [Reg A]
    {w : ℕ} (e : Pos A ≃ Fin w) (F : Sq A) (ε : ℝ) :=
  ∃ (a : ℕ) (l : List (Gate (w+a))), a ≤ c*(n+m) ∧
    l.length ≤ c*(n+m) ∧ Scheduled l (c*(Nat.clog 2 (n+m)+1)) ∧ Meets l e F ε

theorem emit {w m : ℕ} {U : Sq A} {ε : ℝ}
    (h : Approx U (c*(n+m)) (c*(Nat.clog 2 (n+m)+1)) (1/2^(m+1)))
    (e : Pos A ≃ Fin w) (hε : 1/(2:ℝ)^m ≤ ε) : Printed (2*c) n m e U ε := by
  have he : 2*(1/(2:ℝ)^(m+1)) ≤ ε := by
    rw [pow_succ]
    apply le_trans _ hε
    field_simp
    exact le_rfl
  obtain ⟨a,l,ha,hg,⟨t,ht,hu,hd⟩,hm⟩ := h.printed e he
  unfold Printed
  rw [mul_assoc,mul_assoc]
  exact ⟨a,l,ha,hg,⟨t,ht,hu,by omega⟩,hm⟩

theorem controlled_lists (h : Frame.Parallel) :
    ∃ c : ℕ, ∀ n m : ℕ, 0 < n → ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      Printed c n m (plainWires n) (qft n) ε ∧
      Printed c n m (controlledWires n) (ctrl (qft n)) ε := by
  obtain ⟨c,hc⟩ := h
  refine ⟨2*rate c,?_⟩
  intro n m hn ε hε
  have hp := hc n m hn
  obtain ⟨hg,hd⟩ := bounds n m c hn
  have he : c ≤ rate c := by unfold rate; omega
  have ht := control hp
  rw [width_word] at ht
  exact ⟨emit (hp.mono (Nat.mul_le_mul_right _ he)
    (Nat.mul_le_mul_right _ he) le_rfl) _ hε,emit (ht.mono hg hd le_rfl) _ hε⟩

theorem both (h : Restores) :
    ∃ (c b : ℕ) (f : ∀ P, Listing.Source P), ShortGenerator f 1 (2*b) ∧
      ∀ n m : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
        Printed c n m (plainWires n) (qft n) ε ∧
        Printed c n m (controlledWires n) (ctrl (qft n)) ε ∧
        Serial (Listing.build f 1 n m hn) m (Listing.budget 1 (2*b)) ε := by
  have hp := all_widths (one_block h)
  obtain ⟨c,hc⟩ := controlled_lists hp
  obtain ⟨b,_,f,hb,_,ht,_⟩ := successive hp
  refine ⟨c,b,f,hb,?_⟩
  intro n m hn ε hε
  exact ⟨(hc n m hn ε hε).1,(hc n m hn ε hε).2,ht n m hn ε hε⟩

end HexagonV2.Switch
