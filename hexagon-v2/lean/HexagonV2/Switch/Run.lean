import HexagonV2.Switch.Fanout
import HexagonV2.Physical.Pull

/-!
# A controlled schedule for an arbitrary gate list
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

def places (z : Bool × State n) := (copies n z.1,zeros (State n))

theorem prepare (n : ℕ) :
    Computes (places (n:=n)) (47*(n+1)) (27*(Nat.clog 2 n+1)) := by
  have hp := (fanout n).onFirst (State n)
  exact (hp.fork (Computes.zero _ (State n))).mono
    (by simp only [State,width_array,Fintype.card_fin,width_bool]; omega)
    (by omega)

theorem run_control {l : List (Gate n)} (h : Scheduled l d) :
    Builds (ctrl (run l)) (6815*(n+1)+75*l.length) (1800*(Nat.clog 2 n+1)+75*d) := by
  have hb := ((built h).view (banks_layout n)).right Bool
  have hw := Wiring.assoc Bool (State n) (State n × State n)
  have he := (prepare n).pull (hb.view hw)
  dsimp only at he
  apply Builds.mono _ (by omega : 145*(47*(n+1))+75*l.length ≤ _)
    (by omega : 64*(27*(Nat.clog 2 n+1))+72+75*d ≤ _)
  convert he using 1
  ext ⟨b,y⟩ ⟨c,x⟩
  change ctrl (run l) (b,y) (c,x) =
    onRight Bool ((run (spread l)).submatrix (banks n) (banks n))
      (b,(y,copies n b,zeros (State n))) (c,(x,copies n c,zeros (State n)))
  rw [onRight_apply,ctrl,branches_apply]
  by_cases hbc : b=c
  · subst c
    simp only [if_true,submatrix_apply]
    exact (parallel_control l x y b).symm
  · simp [hbc]

omit [Fintype A] in
theorem block_control {U : Sq A} (h : Builds U g d) :
    Builds (ctrl U) (6815*(width A+g+1)+76*g)
      (1800*(Nat.clog 2 (width A+g)+1)+75*d) := by
  obtain ⟨a,l,ha,hg,hd,hu⟩ := h.list (Assembly.pos A)
  have he := (run_control hd).view
    ((Wiring.refl Bool).prod (record_wire (Assembly.pos A) a))
  have hs := (he.view (Wiring.assoc Bool A (Word a))).hide
  have hq : Nat.clog 2 (width A+a) ≤ Nat.clog 2 (width A+g) := by
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.add_le_add_left ha _).trans (Nat.le_pow_clog (by decide) _))
  apply Builds.mono _ (by rw [width_word]; omega :
    6815*(width A+a+1)+75*l.length+width (Word a) ≤ _)
    (by omega : 1800*(Nat.clog 2 (width A+a)+1)+75*d ≤ _)
  convert hs using 1
  ext ⟨b,y⟩ ⟨c,x⟩
  change ctrl U (b,y) (c,x) =
    ctrl (run l) (b,record (Assembly.pos A) a (y,zeros _)) (c,record (Assembly.pos A) a (x,zeros _))
  rw [record_zero,record_zero,ctrl,ctrl,branches_apply,branches_apply,← hu]
  cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true,submatrix_apply,
    Matrix.one_apply,(initial_holds (Assembly.pos A) a).injective.eq_iff]

end HexagonV2.Switch
