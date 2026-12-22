import HexagonV2.Switch.Templates

/-!
# A constant depth factor per input layer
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

def footprint (l : List (Gate n)) :=
  l.foldr (fun v s => cluster v ∪ s) ∅

theorem separate {v : Gate n} {l : List (Gate n)}
    (h : ∀ w ∈ l, Disjoint (touches v) (touches w)) :
    Disjoint (cluster v) (footprint l) := by
  induction l with
  | nil => simp [footprint]
  | cons u l ih =>
    rw [List.forall_mem_cons] at h
    exact disjoint_union_right.mpr ⟨isolated h.1,ih h.2⟩

def spread (l : List (Gate n)) := l.flatMap expand

theorem one_layer (l : List (Gate n)) (h : Legal l) :
    Placed (footprint l) (run (spread l)) (75*l.length) 75 := by
  induction l with
  | nil => exact Placed.idle _ _ _
  | cons v l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    change Placed _ (run (expand v ++ spread l)) _ _
    rw [run_append,List.length_cons,Nat.mul_succ,add_comm]
    exact (local_bound v).beside (ih h₂) (separate h₁)

theorem scheduled {l : List (Gate n)} (h : Scheduled l d) :
    Placed univ (run (spread l)) (75*l.length) (75*d) := by
  obtain ⟨ls,rfl,hl,hd⟩ := h
  induction ls generalizing d with
  | nil => exact Placed.idle _ _ _
  | cons u ls ih =>
    rw [List.length_cons] at hd
    rw [List.forall_mem_cons] at hl
    have hu := (one_layer u hl.1).mono (subset_univ _) le_rfl le_rfl
    have hv := ih hl.2 (by omega : ls.length ≤ d-1)
    rw [List.flatten_cons,List.length_append,mul_add,spread,List.flatMap_append,run_append]
    exact (hu.seq hv).mono (by rfl) le_rfl (by omega)

theorem built {l : List (Gate n)} (h : Scheduled l d) :
    Builds (run (spread l)) (75*l.length) (75*d) := by
  obtain ⟨k,hk,_,hg,hd⟩ := scheduled h
  rw [← hk]
  exact whole k hg hd

end HexagonV2.Switch
