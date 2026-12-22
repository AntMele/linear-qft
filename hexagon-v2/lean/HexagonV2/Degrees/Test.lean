import HexagonV2.Degrees.Sums

/-!
# Checking a proposed list of lengths

Each leaf is live if and only if its degree is positive. Two totals
and the nonemptiness test give the remaining conditions.
-/

noncomputable section
namespace HexagonV2.Degrees
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Transport
open HexagonV2.Arithmetic HexagonV2.Expansion HexagonV2.Marks HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Multiplicity
open UnitaryQFT.Preprocessing.Wired.Select
open scoped Classical
variable {p g n s k w c a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem flag_cost : ∃ c : ℕ, ∀ {g p : ℕ}, g ≤ 2^p →
    Computes (fun y : ListData g p => decide (correctFlags y))
      (c*((g+1)*(p+1))) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := threshold_cost
  obtain ⟨b,hb⟩ := Local.of_fun (fun z : Bool × Bool => z.1 == z.2)
  refine ⟨2*a+b+10,fun {g p} hg => ?_⟩
  have he := ((clear_cost ha (Word p)).onFirst (Word p)).onSecond Bool
  have h₀ := (Pick.fst Bool (Pairing p)).compute
  have h := (((h₀.fork he).seq hb).rows (Fin g)).seq (clear_cost ha (Fin g → Bool))
  apply (h.change ?_).mono
  · simp only [Fintype.card_fin,width_array,width_word,width_bool]
    ring_nf; omega
  · have hi := Nat.mul_le_mul_left a
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hg)
    have hj := Nat.mul_le_mul_left a (round_length p).2
    simp only [width_word,width_array,width_bool,mul_one,Fintype.card_fin]
    ring_nf at hi hj ⊢
    omega
  · intro y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,correctFlags,zeros_array,funext_iff]
    apply forall_congr'
    intro i
    cases (y i).1 <;> by_cases he : (y i).2.1 = 0 <;> simp [he]

theorem back_cost (g p : ℕ) :
    Computes (back (g:=g) (p:=p)) (10*(g*(p+p))) 9 := by
  have h := ((Pick.snd Bool (Pairing p)).compute.rows (Fin g)).output
    (split_layout _ _ _)
  simpa only [Pairing,width_prod,width_word,Fintype.card_fin,mul_left_comm] using h


theorem test_cost : ∃ c : ℕ, ∀ {g p : ℕ}, g ≤ 2^p →
    Computes (fun y : ListData g p => decide (test y))
      (c*((g+1)*(p+1))) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := flag_cost
  obtain ⟨b,hb⟩ := test_cap
  obtain ⟨t,ht⟩ := Local.of_fun (fun z : Bool × Bool × Bool × Bool =>
    z.1 && !z.2.1 && z.2.2.1 && z.2.2.2)
  refine ⟨a+3*b+t+25,fun {g p} hg => ?_⟩
  have ht₁ := (hb hg 0).onFirst (Counts g p)
  have ht₂ := (hb hg (slots p)).onFirst (Counts g p)
  have ht₃ := (hb hg (extra p - 1)).onSecond (Counts g p)
  have hh := ((ha hg).fork ((back_cost g p).seq (ht₁.fork (ht₂.fork ht₃)))).seq ht
  apply (hh.change ?_).mono
  · ring_nf; omega
  · ring_nf; omega
  · intro y
    have hu : 0 < extra p := by unfold extra slots; positivity
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
      test,not_le,and_assoc]
    simp only [show ∀ x, x ≤ extra p - 1 ↔ x < extra p by intro; omega]

end HexagonV2.Degrees
