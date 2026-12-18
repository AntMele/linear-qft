import LinearQFT.Classical.Memory

/-!
The binary decoder as a single program, independent of all dimensions.
A positive depth authorizes a pop. An eligible bit toggles its incident
checks and pushes its neighborhood. The loop bound is valid on arbitrary
syndromes. If a residual syndrome remains we return the all-zero guess.
-/

namespace LinearQFT.DecodeRAM
open RAM RAM.Expr RAM.Cmd Decoder

def votes : Val :=
  .total .edge .d (.load .unsat 0 (.load .col (.reg .head) (.reg .edge)))

def toggle (b : Bank) (i : Val) : Code :=
  .put b 0 i (1 - .load b 0 i)

def changeChecks : Code :=
  .loop .edge .d (toggle .unsat (.load .col (.reg .head) (.reg .edge)))

def pushAdjacent : Code :=
  .put .depth 0 0 (.reg .tail + .load .adjLen 0 (.reg .head)) ▷
  .fill .stack 0 (.limit - .load .depth 0 0) (.load .adjLen 0 (.reg .head))
    .slot .neighborhood (.load .adjacent (.reg .head) (.reg .slot))

def flipBit : Code :=
  toggle .guess (.reg .head) ▷ changeChecks ▷ pushAdjacent

def pop : Code :=
  .branch (.load .depth 0 0)
    (.localReg .head (.load .stack 0 (.limit - .load .depth 0 0))
      (.localReg .tail (.load .depth 0 0 - 1)
        (.branch (votes - .half (.size .d)) flipBit (.put .depth 0 0 (.reg .tail)))))
    .idle

def zeroGuess : Code := .tab .guess 0 .msg .m 0

def initStack : Code :=
  zeroGuess ▷
  .put .depth 0 0 (.size .m) ▷
  .fill .stack 0 (.limit - .size .m) (.size .m) .slot .m (.reg .slot)

def binary : Code :=
  initStack ▷
  .loop .pass .fuel pop ▷
  .branch (.total .check .h (.load .unsat 0 (.reg .check))) zeroGuess .idle

variable {m h p d D : ℕ}

theorem init_spec (a : Mem) (l : Env) {r : Mask h} (hu : HasMask (a .unsat 0) r) :
    let s := shape m h p d D
    let b := initStack.exec s l a
    Preserves a b ∧ Matches s b (start m r) := by
  have hm : m ≤ limit m h p d D := by unfold limit; omega
  simp only [initStack, zeroGuess, exec, tab_exec, eval, cap_eq, size_eq, size, min_self,
    Nat.zero_min]
  constructor
  · intro k hg _ hs hd
    simp [write, hg, hs, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [write, start]
  · simpa [write, start] using hu
  · simp [write, start]
  · simpa [start] using hm
  · intro i hi
    have hi' : i < m := by simpa [start] using hi
    have hlt : limit m h p d D - m + i < limit m h p d D - m + m := by omega
    simp [write, start, patch, hlt, min_eq_left (hi'.le.trans hm)]

end LinearQFT.DecodeRAM
