import HexagonV2.Printing.Serial
import HexagonV2.Switch.List

/-!
# Binary streams of the scheduled circuits

Decoding recovers the very list with the displayed schedule and
error bounds. After fixing the integer precision, one list works for
every admissible real error tolerance.
-/

namespace HexagonV2
open LinearQFT LinearQFT.Circuit Matrix UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] [Reg A]
  {c n m w : ℕ} {e : Pos A ≃ Fin w} {F : Sq A} {δ : ℝ}

namespace Printing

def ScheduledStream (c n m : ℕ) {A : Type} [Fintype A] [DecidableEq A] [Reg A]
    {w : ℕ} (e : Pos A ≃ Fin w) (F : Sq A) (δ : ℝ) :=
  ∃ (a : ℕ) (gs : List (Gate (w+a))), a ≤ c*(n+m) ∧ gs.length ≤ c*(n+m) ∧
    Scheduled gs (c*(Nat.clog 2 (n+m)+1)) ∧
    Emission gs (Binary.write gs) (limit (c+2) (n+m)) ∧
    ∀ ε : ℝ, δ ≤ ε → Meets gs e F ε

end Printing

open Printing

theorem Switch.Printed.stream (h : Switch.Printed c n m e F δ)
    (hn : 0 < n) (hw : w ≤ 1+n) :
    ScheduledStream c n m e F δ := by
  obtain ⟨a,gs,ha,hg,hs,hm⟩ := h
  have ha' : w+a ≤ (c+2)*(n+m) := by rw [add_mul]; omega
  have hg' := hg.trans (Nat.mul_le_mul_right _ (show c ≤ c+2 by omega))
  refine ⟨a,gs,ha,hg,hs,Printing.emit (by omega) ha' gs hg',fun ε he => ?_⟩
  exact ⟨hm.joint.trans (by gcongr),hm.tp,hm.diamond.trans he⟩

namespace Printing

def ScheduledPair (c n m : ℕ) :=
  ScheduledStream c n m (plainWires n) (qft n) (1/(2:ℝ)^m) ∧
  ScheduledStream c n m (controlledWires n) (ctrl (qft n)) (1/(2:ℝ)^m)

theorem scheduled (h : Frame.Parallel) :
    ∃ c : ℕ, ∀ n m : ℕ, 0 < n → ScheduledPair c n m := by
  obtain ⟨c,hc⟩ := Switch.controlled_lists h
  refine ⟨c,fun n m hn => ?_⟩
  obtain ⟨hu,hv⟩ := hc n m hn _ le_rfl
  exact ⟨hu.stream hn (by omega),hv.stream hn (by omega)⟩

/-- One binary writer handles all four lists. The time bound
starts with the numbered records and the highest wire in binary.
Neither finding the lists nor generating the short transform is
charged to this writer. -/
theorem both (h : Frame.Restores) :
    ∃ (c b : ℕ) (f : ∀ P, Listing.Source P), Listing.ShortGenerator f 1 (2*b) ∧
      ∀ n m : ℕ, ∀ hn : 0 < n,
        ScheduledPair c n m ∧
        SerialStreams (Listing.build f 1 n m hn) (limit (Listing.budget 1 (2*b)+2) (n+m)) ∧
        ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
          Serial (Listing.build f 1 n m hn) m (Listing.budget 1 (2*b)) ε := by
  obtain ⟨c,b,f,hf,hb⟩ := Switch.both h
  refine ⟨c,b,f,hf,fun n m hn => ?_⟩
  obtain ⟨hu,hv,hs⟩ := hb n m hn _ le_rfl
  exact ⟨⟨hu.stream hn (by omega),hv.stream hn (by omega)⟩,hs.streams hn,
    fun ε he => (hb n m hn ε he).2.2⟩

end Printing
end HexagonV2
