import LinearQFT.Circuit.Program

/-! A circuit that uses short angle descriptions also fits a larger precision budget. -/

noncomputable section
namespace LinearQFT.Circuit
variable {A B : Type} [Reg A] [Reg B] {P J g s r : ℕ}

def Readout.precision {V : Sq A} (R : Readout P V g) (hp : P ≤ J) : Readout J V g where
  wire := R.wire
  time := R.time
  gate := R.gate
  cost i j := (R.cost i j).precision hp
  causal := R.causal
  row := R.row

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem Program.precision {F : Process A B} (h : Program P F g s r) (hp : P ≤ J) :
    Program J F g s r := by
  induction h with
  | coherent h => exact .coherent (h.precision hp)
  | reset => exact .reset _ _
  | read _ h => exact .read _ (h.precision hp)
  | bind _ _ ih ih' => exact .bind ih ih'
  | coins _ ih => exact .coins ih
  | left _ _ ih => exact .left ih _
  | view _ ho hi ih => exact .view ih ho hi
  | rename _ e hk ih => exact .rename ih e hk
  | mono _ hg hs hr ih => exact .mono ih hg hs hr

end LinearQFT.Circuit
