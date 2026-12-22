import HexagonV2.Simultaneous.Lower

/-!
# Minimizing over all schedules

A depth is attainable when it is the actual length of a list of legal
layers. All auxiliary widths and all gate lists are allowed. The two
minima refer to separate optimization problems. The subsequent
construction attains their asymptotic bounds with one circuit.
-/

noncomputable section
namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

def depths (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) : Set ℕ :=
  {d | ∃ (a : ℕ) (layers : List (List (Gate (w+a)))),
    layers.length = d ∧ (∀ layer ∈ layers, Legal layer) ∧
    Process.diamond (output layers.flatten e) (Process.single V) ≤ ε}

def minimumDepth (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) := sInf (depths e V ε)

structure OptimalDepth (e : Pos A ≃ Fin w) (V : Sq A) (n C : ℕ) (ε : ℝ) : Prop where
  attained : minimumDepth e V ε ∈ depths e V ε
  positive : 0 < minimumDepth e V ε
  data : n/2 ≤ 12 * 2^minimumDepth e V ε
  precision_bound : precision ε ≤ 2^minimumDepth e V ε + 4
  additive : Nat.clog 2 (n + precision ε) ≤ minimumDepth e V ε + 5
  lower : Nat.clog 2 (n + precision ε) ≤ 6 * minimumDepth e V ε
  upper : minimumDepth e V ε ≤ C * Nat.clog 2 (n + precision ε)

theorem minimum_le_list {l : List (Gate (w+a))}
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    minimum e V ε ≤ l.length :=
  Nat.sInf_le (s:=costs e V ε) ⟨a,l,rfl,hd⟩

theorem minimumDepth_le {l : List (Gate (w+a))} (hs : Scheduled l d)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    minimumDepth e V ε ≤ d := by
  obtain ⟨layers,rfl,hl,hh⟩ := hs
  exact (Nat.sInf_le (s:=depths e V ε) ⟨a,layers,rfl,hl,hd⟩).trans hh

theorem optimal_depth_of_list (h : LowerBounds e V n ε) {l : List (Gate (w+a))}
    (hs : Scheduled l (C * Nat.clog 2 (n + precision ε)))
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    OptimalDepth e V n C ε := by
  have hu := minimumDepth_le hs hd
  obtain ⟨layers,rfl,hl,_⟩ := hs
  have hm : minimumDepth e V ε ∈ depths e V ε :=
    Nat.sInf_mem ⟨layers.length,a,layers,rfl,hl,hd⟩
  obtain ⟨b,best,hb,hlegal,he⟩ := hm
  have hs' : Scheduled best.flatten (minimumDepth e V ε) := ⟨best,rfl,hlegal,hb.le⟩
  obtain ⟨hp,hq,hr,ht⟩ := h.depth b _ _ hs' he
  exact ⟨⟨b,best,hb,hlegal,he⟩,hp,hq,hr,ht,by omega,hu⟩

end HexagonV2
