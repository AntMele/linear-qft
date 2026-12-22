import HexagonV2.Switch.Locations

/-!
# Supports of the three controlled gate templates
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

variable {S : Finset (Fin N)} {i j k : Fin N}

theorem powers (hi : i ∈ S) (k : ℕ) : Uses S (Control.powT i k) := by
  intro u hu
  rw [Control.powT,List.mem_replicate] at hu
  rw [hu.2]
  exact singleton_subset_iff.mpr hi

theorem h_template (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    Uses S (Control.ch i j h) := by
  simp only [Control.ch,uses_append,uses_cons,uses_nil,touches,insert_subset_iff,
    singleton_subset_iff,hi,hj,powers hj,and_self]

theorem toff_template (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (h : i ≠ j) (p : i ≠ k) (s : j ≠ k) :
    Uses S (Control.toff i j k h p s) := by
  simp only [Control.toff,Control.ccz,Control.xorT,Control.tripleT,
    uses_append,uses_cons,uses_nil,touches,insert_subset_iff,singleton_subset_iff,
    hi,hj,hk,powers hi,powers hj,powers hk,and_self]

theorem t_template (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (h : i ≠ j) (p : i ≠ k) (s : j ≠ k) :
    Uses S (Control.ct i j k h p s) := by
  have hh := toff_template hi hj hk h p s
  exact uses_append.mpr ⟨uses_append.mpr ⟨hh,powers hk _⟩,hh⟩

def expand (v : Gate n) := Control.single (pins (first v)) v

theorem local_uses (v : Gate n) : Uses (cluster v) (expand v) := by
  have hp := flag_mem v
  have ht := temp_mem v
  have hd := data_mem v
  cases v with
  | H i => exact h_template hp (hd i (by simp [touches])) _
  | T i => exact t_template hp (hd i (by simp [touches])) ht _ _ _
  | CNOT i j h =>
    exact toff_template hp (hd i (by simp [touches])) (hd j (by simp [touches])) _ _ _

theorem local_bound (v : Gate n) :
    Placed (cluster v) (run (expand v)) 75 75 :=
  ⟨_,rfl,local_uses v,Control.one_length _ _,serial _ (Control.one_length _ _)⟩

end HexagonV2.Switch
