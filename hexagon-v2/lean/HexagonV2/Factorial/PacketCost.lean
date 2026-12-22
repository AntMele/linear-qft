import HexagonV2.Factorial.Verifier
import HexagonV2.Lookup.Budget

/-!
# Preparing the two checks for every row

Each input is used twice. The first read checks all the samples in
that row. The second keeps just the index and the endpoint words.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def bigger (x : Bool × Bool × Bool) : Bool := x.1 && (!x.2.1 || !x.2.2)

private theorem multiple_cost :
    ∃ c : ℕ, ∀ p H, Cost (p+1) (p+1) c (multiple (p:=p) H) := by
  obtain ⟨b,hb⟩ := Local.boolean bigger
  refine ⟨b+1000,fun p H => ?_⟩
  have ha := (Pick.fst Bool (Word p × Header p)).compute
  have hj := (((Pick.fst (Word p) (Word p × Word p)).compute.onSecond (Word p)).onSecond Bool).seq
    (compare_cost p H)
  have hJ := ((((Pick.fst (Word p) (Word p)).compute.onSecond (Word p)).onSecond
    (Word p)).onSecond Bool).seq (compare_cost p H)
  apply (Cost.of_comp ((ha.fork (hj.fork hJ)).seq hb) ?_ ?_).change
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp [bigger, multiple]
  · simp only [width_bool, width_word]
    ring_nf
    omega
  · ring_nf
    omega

private theorem fields_cost (p : ℕ) :
    Cost (p+1) (p+1) 20 (fun x : Meta p => (x.2.1, x.2.2.2.2)) := by
  have hg := (Pick.fst (Word p) (Header p)).compute.onSecond Bool
  have hr := (((Pick.snd (Word p) (Word p)).compute.onSecond (Word p)).onSecond
    (Word p)).onSecond Bool
  exact Cost.of_comp (hg.fork hr) (by rw [width_word]; omega) (by omega)

private theorem panel_cost (p H : ℕ) (hH : 0 < H) :
    Cost (H*(p+1)) (p+1) 100 (panel (p:=p) (H:=H)) := by
  have hr := (Pick.snd (Word p) (Header p)).compute.onSecond Bool
  have hp := hr.tensor (Computes.copy (Draws p H))
  refine Cost.of_comp hp ?_ (by omega)
  simp only [Draws, Header, width_array, width_prod, width_word, Fintype.card_fin]
  have hw := Nat.le_mul_of_pos_left p hH
  ring_nf at hw ⊢
  omega

private theorem per_slot {A B : Type} [LinearQFT.Circuit.Reg A] [LinearQFT.Circuit.Reg B]
    [DecidableEq A] [DecidableEq B] {f : A → B} (hH : 0 < H)
    (hf : Cost (p+1) (p+1) c f) : Cost (H*(p+1)) (p+1) c f :=
  Cost.of_comp hf.comp (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hH)) le_rfl

theorem packet_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p → ∀ hH : 0 < 2^h,
      Cost (2^h*(p+1)) (p+1) c (packet (p:=p) hH) := by
  obtain ⟨b,hb⟩ := multiple_cost
  obtain ⟨a,ha⟩ := ends_cost
  refine ⟨b+(20+(100+a)),fun {p h} hh hH => ?_⟩
  have he : Cost (p+1) (p+1) a (ends (p:=p) hH) := ha hh hH
  have hx := (panel_cost p _ hH).seq (per_slot hH he)
  have hy := (per_slot hH (fields_cost p)).onFirst (Draws p (2^h))
  exact ((per_slot hH (hb p (2^h))).onFirst (Draws p (2^h))).fork (hy.fork hx)

private def ifLive (x : Bool × Bool) : Bool := !x.1 || x.2

theorem testRow_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p →
      Cost (2^h*(p+1)) (p+1) c (testRow (p:=p) (H:=2^h)) := by
  obtain ⟨a,ha⟩ := local_cost
  obtain ⟨b,hb⟩ := Local.boolean ifLive
  refine ⟨(10+(100+a))+b,fun {p h} hh => ?_⟩
  have hH : 0 < 2^h := by positivity
  have hl : Cost (p+1) (p+1) 10 (fun x : Source p (2^h) => x.1.1) :=
    Cost.of_comp ((Pick.fst Bool (Word p × Header p)).compute.onFirst (Draws p (2^h)))
      (by rw [width_bool]; omega) (by omega)
  have ht : Cost (2^h*(p+1)) (p+1) a
      (fun x : Row p (2^h) => decide (localOK x)) := ha hh
  exact ((per_slot hH hl).fork ((panel_cost p _ hH).seq ht)).seq
    (per_slot hH (Cost.single (Scale.word p) hb))

end HexagonV2.Factorial
