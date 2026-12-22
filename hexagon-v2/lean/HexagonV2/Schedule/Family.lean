import HexagonV2.Schedule.Seeds
import HexagonV2.Plug.Family

/-!
# Word subroutines in the overlapping circuit

The same batches witnessing the error bound admit physical schedules
for every parallel row of word preparations. These bounds cover both
the data lists and the lists of probes.
-/

noncomputable section
namespace HexagonV2.Schedule
open LinearQFT Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {n m k d t : ℕ} {S T : Finset (Fin n)} {x y : List (Gate n)}

open HexagonV2.Plug HexagonV2.Erase HexagonV2.Correction
variable {I : Type} [Fintype I] [DecidableEq I] {s q C P l : ℕ}

def factor (C : ℕ) := 7*(1+C)*(2+C)*2048

omit [DecidableEq I] in
theorem seed_bounds {p : Ingredients I s} (h : p.budget q C) (hs : s ≤ 2*q)
    (hq : q ≤ 2048*l) (hc : Fintype.card I * q ≤ P) :
    Stages p P l (factor C) := by
  intro J _ _ hj
  have hm : Fintype.card J ≤ (1+C)*Fintype.card I := by
    rw [add_mul,one_mul]; exact hj.trans (Nat.add_le_add_left h.1 _)
  have he : Fintype.card J * (s+p.a) ≤ factor C * P := by
    have hu : s+p.a ≤ (2+C)*q := by rw [add_mul]; exact Nat.add_le_add hs h.2.2.1
    calc
      _ ≤ ((1+C)*Fintype.card I)*((2+C)*q) := Nat.mul_le_mul hm hu
      _ = ((1+C)*(2+C))*(Fintype.card I*q) := by ring
      _ ≤ _ := Nat.mul_le_mul (by unfold factor; nlinarith) hc
  have hd : 7*(C*q) ≤ factor C * l := by
    calc
      _ ≤ 7*(C*(2048*l)) := by gcongr
      _ = (7*C*2048)*l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold factor; nlinarith)
  have hl : 7*(Fintype.card J * (C*q)) ≤ factor C * P := by
    calc
      _ ≤ 7*((1+C)*Fintype.card I * (C*q)) := by gcongr
      _ = (7*(1+C)*C)*(Fintype.card I*q) := by ring
      _ ≤ _ := Nat.mul_le_mul (by unfold factor; nlinarith) hc
  obtain ⟨a,b⟩ := seeds h J
  exact ⟨_,he,a.mono (by omega) (by omega),b.mono hl hd⟩

theorem scheduled_seeds :
    ∃ c : ℕ, ∀ (l : ℕ) (hl : 16 ≤ l), ∃ b : Batches l,
      (b.plan hl).meets (qft (2^l)) (2^l/4) ∧
        Stages b.wide (2^l) l c ∧ Stages b.small (2^l) l c := by
  obtain ⟨C,h⟩ := batch_overlap
  refine ⟨factor C,?_⟩
  intro l hl
  obtain ⟨b,hb,he⟩ := h l hl
  have hh := (eighth_bounds (l:=l) (by omega)).2
  have heq : Fintype.card (Fin (overlapCount l)) * (eighth l*8) ≤ 2^l := by
    rw [Fintype.card_fin,mul_comm,← word_divides hl]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact ⟨b,he,seed_bounds hb.1 (by omega) (by omega) heq,
    seed_bounds hb.2 (by omega) (by omega) heq⟩

end HexagonV2.Schedule
