import LinearQFT.Circuit.Bounds
import LinearQFT.Scaling.Parameters

/-!
Lemma III.1. The input of the consumer includes all Q resource registers.
Their preparation is excluded here and accounted for in Lemma IV.1.
-/

noncomputable section
namespace LinearQFT.Blocks.Layout
open Circuit Factory Slot Matrix

variable {b n L : ℕ}

def consumer (s : Layout b n L) :
    Process (Word n × Wires (2*b) (copies L)) (Word n) :=
  (feed (copies L) s.schedule).seq (Process.single (perm s.routing))

def givenIdeal (s : Layout b n L) : Process (Word n) (Word n) :=
  (Process.single (appendKet (Word n) (clean (2*b) (copies L)))).seq s.consumer

theorem consumer_act (s : Layout b n L) (X : Sq (Word n)) :
    s.givenIdeal.act X = (Process.single s.approx).act X := by
  have he := s.finish_exact.act X
  rw [finish,Process.seq_act] at he
  rw [givenIdeal,Process.seq_act,Process.single_act,append_act,consumer,Process.seq_act,
    feed_clean _ _ s.schedule_length.le,he,Process.single_act]

theorem consumer_program (s : Layout b n L) (hb : b ≤ n) :
    Program (2*b+1) s.consumer (903*n) (n+copies L*(4*b)+6*b) 0 := by
  have h := s.dimensions.2.2.1
  have hf := feed_program (AllFit.schedule s (P := 2*b+1) (by omega) (by omega)) (copies L)
  have he := (Scaling.resources s hb).2.1
  refine (hf.seq (Program.coherent (output_cost s))).mono ?_ ?_ le_rfl
  · rw [← mul_assoc,mul_comm (copies L) 150,mul_assoc]
    omega
  · rw [width_word]
    apply max_le
    · exact le_of_eq (by ring)
    · omega

theorem implementation (s : Layout b n L) (hb : b ≤ n) :
    copies L = 2*⌈(n:ℝ)/b⌉₊ - 1 ∧ IsIso s.approx ∧
    Near s.approx (qft n) (truncError b L) ∧
    Program (2*b+1) s.consumer (903*n) (n+copies L*(4*b)+6*b) 0 ∧
    s.givenIdeal.DiamondLE (Process.single s.approx) 0 := by
  refine ⟨by rw [copies,s.count],s.iso,s.error,s.consumer_program hb,?_⟩
  intro R _ _ X _
  rw [Process.ext_ref s.consumer_act X,sub_self]
  exact TraceLE.zero

theorem implementation_at_accuracy {δ : ℝ} (hn : 0 < n) (hd : 0 < δ) (h1 : δ ≤ 1) :
    let b := Blocks.width n δ
    ∃ (L : ℕ) (s : Layout b n L),
      copies L = 2*⌈(n:ℝ)/b⌉₊ - 1 ∧ Near s.approx (qft n) δ ∧
      Program (2*b+1) s.consumer (903*n) (n+copies L*(4*b)+6*b) 0 ∧
      s.givenIdeal.DiamondLE (Process.single s.approx) 0 := by
  obtain ⟨L,⟨s⟩⟩ := layout_exists (width_pos hn hd h1) hn
  obtain ⟨hc,_,_,hp,he⟩ := s.implementation (width_le n δ)
  exact ⟨L,s,hc,s.target hd,hp,he⟩

end LinearQFT.Blocks.Layout
