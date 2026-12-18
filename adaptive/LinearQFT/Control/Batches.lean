import LinearQFT.Control.Feed
import LinearQFT.Control.Inspection

/-! Addressing the alternating check banks and the current set of jobs. -/

noncomputable section
namespace LinearQFT.Control
open Assembly DecodeRAM Factory Blocks

def parity (i : ℕ) := i.testBit 0

theorem parity_succ (i : ℕ) : parity (i+1) = !(parity i) := by
  simp only [parity,Nat.testBit_zero]
  by_cases h : i % 2 = 1
  · have hh : (i+1)%2 ≠ 1 := by omega
    simp [h,hh]
  · have hh : (i+1)%2 = 1 := by omega
    simp [h,hh]

def stage (p h w d D : ℕ) (a : Mem) (l : List Job) (i : ℕ) :=
  stepTraces p h w d D a (parity i) (chunk (2*h) (2*h*i) l)

def release (p h i : ℕ) :=
  traceOf (observe (held p h (parity i)) (checkOrder p h))

theorem stages (p h w d D : ℕ) (a : Mem) (l : List Job) (B i : ℕ) :
    streamTraces p h w d D a B (parity i) (l.drop (2*h*i)) =
      follow (chain B (fun j => stage p h w d D a l (i+j.val))) (release p h (i+B)) := by
  induction B generalizing i with
  | zero => rw [streamTraces,chain,follow_nil,Nat.add_zero]; rfl
  | succ B ih =>
    rw [streamTraces,chain,follow_assoc,List.drop_drop,← parity_succ,← Nat.mul_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_right_comm i 1]
    simp only [Nat.add_assoc]
    rfl

theorem stages_zero (p h w d D : ℕ) (a : Mem) (l : List Job) (B : ℕ) :
    streamTraces p h w d D a B false l =
      follow (chain B (fun j => stage p h w d D a l j.val)) (release p h B) := by
  simpa only [Nat.mul_zero,List.drop_zero,Nat.zero_add,show parity 0 = false by rfl]
    using stages p h w d D a l B 0

variable {X : Type} {s : Scope X} {b n L h p i : X → ℕ} {d : ℕ}

theorem Known.parity (hi : Known s i) : Known s (fun a => (Control.parity (i a)).toNat) :=
  hi.test (Known.lit _ 0)

theorem Known.not {v : X → Bool} (hv : Known s (fun i => (v i).toNat)) :
    Known s (fun i => (!v i).toNat) := by
  apply (hv.unary .complement).change
  intro i
  cases v i <;> rfl

namespace RoundArgs

theorem ext {Y : Type} {t : Scope Y} {f : Y → X} (u : RoundArgs s p h d)
    (he : ScopeExt s t f) (hw : ∀ j, (t j).width = (s (f j)).width)
    (ht : ∀ j, (t j).table = (s (f j)).table) :
    RoundArgs t (fun j => p (f j)) (fun j => h (f j)) d :=
  ⟨he u.word,he u.rows,fun j => u.pos _,fun j => u.nonempty _,
    fun j => (hw j).symm ▸ u.room (f j),fun j => (hw j).symm ▸ u.three (f j),
    fun j => (hw j).symm ▸ u.capacity (f j),fun j i k => by rw [hw,ht]; exact u.col _ i k⟩

theorem generate (u : RoundArgs s (fun a => 2*b a) h d)
    (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hq : Known s (fun a => copies (L a))) (hi : Known s i) (w D : ℕ) :
    Drives s (fun a => stage (2*b a) (h a) w d D (s a).table (jobs data (l a)) (i a))
      (effort (fun a => 2*b a) h) := by
  have hud := hi.parity
  have hnot := Known.not (v := fun a => parity (i a)) hud
  have hx := RowArgs.bundle (b := fun a => !(parity (i a))) hnot u.rows
  have hy := RowArgs.bank (b := fun a => parity (i a)) hud (Known.lit _ 0)
  have hz := RowArgs.bank (b := fun a => parity (i a)) hud u.rows
  have hr := u.round hx hy hz w D
  let v := fun a => 2*h a*i a
  have hf := Drives.feed l (hb.bind v) (hn.bind v) (u.rows.double.bind v) (Known.bound s v)
    (hq.bind v) u.width u.three (fun a => by
      change 2*h a ≤ (s a).width
      have := u.capacity a
      omega)
  have hh := Drives.product (g := fun a => 2*h a*(2*b a+1)) u.rows.double hi hf
  apply hr.thenDo
  apply hh.scale 5
  intro a
  have := bit_length (2*h a)
  dsimp [effort]
  nlinarith [Nat.zero_le (h a*b a)]

end RoundArgs
end LinearQFT.Control
