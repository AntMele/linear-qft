import LinearQFT.Workspace.Header

/-!
The live classical state. We count the graph construction, the finite
row stack, the largest decoder scratch bank, a complete incoming reply,
and scalar registers. Instructions are streamed to the quantum computer.
-/

namespace LinearQFT.Control
open Scaling Uniform Factory

variable {n w : ℕ} {a : DecodeRAM.Mem}

theorem initial_resident {b h L B : ℕ} (hfit : (initial w a n b h L B).Fits 2) :
    Resident w 5 (initial w a n b h L B) := by
  refine ⟨rfl,hfit.mono (by decide),?_⟩
  intro i j h
  by_cases hj : j = 0
  · have hi : 5 ≤ i := by unfold columns at h; omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm,hj]
    rfl
  · simp [initial,unitRow,hj]

theorem boot_resident {H : Header} (hs : (H.boot n).Fits 2) :
    Resident (H.width n) 5 (H.boot n) := initial_resident hs

namespace Controller

variable (C : Controller)

/-- The graph time also pays for one bit cell per bit operation.
All buffers and all loop counters in the main program are reusable. -/
def storage (n k : ℕ) :=
  let w := C.header.width n
  C.header.work n + (C.header.scalar + C.script.registers)*C.wordBits n +
    stackBits w k + (C.script.bankFactor+4)*(w+1)^2

def WorksIn (n B : ℕ) : Prop :=
  ∃ k, (∀ t, C.script.live (C.header.boot n) t → Resident (C.header.width n) k t) ∧
    C.storage n k ≤ B

def spaceFactor (k a b : ℕ) :=
  b + (C.header.scalar+C.script.registers)*a +
    (8*k*k+C.script.bankFactor+4)*(C.header.field+1)^2

theorem storage_bound {n a b : ℕ} (k : ℕ) (hg : C.header.work n ≤ b*bits n^2)
    (hw : C.wordBits n ≤ a*bits n) : C.storage n k ≤ C.spaceFactor k a b * bits n^2 := by
  let w := C.header.width n
  let c := C.header.scalar + C.script.registers
  have he : w+1 ≤ (C.header.field+1)*bits n := by
    unfold w Header.width
    rw [add_mul,one_mul]
    have := bits_pos n
    omega
  have ht := Nat.mul_le_mul_left c (hw.trans
    (Nat.mul_le_mul_left a (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
  calc
    _ = C.header.work n + c*C.wordBits n +
        (8*k*k+C.script.bankFactor+4)*(w+1)^2 := by
      unfold storage stackBits columns w c
      ring
    _ ≤ b*bits n^2+c*(a*bits n^2) +
        (8*k*k+C.script.bankFactor+4)*((C.header.field+1)*bits n)^2 :=
      Nat.add_le_add (Nat.add_le_add hg ht) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2))
    _ = _ := by unfold spaceFactor c; ring

theorem bounded (a b : ℕ) :
    ∃ B, ∀ n : ℕ, (C.header.boot n).Fits 2 → C.header.work n ≤ b*bits n^2 →
      C.wordBits n ≤ a*bits n → C.WorksIn n (B*bits n^2) := by
  obtain ⟨k,hk⟩ := C.script.frame_bound 5
  exact ⟨C.spaceFactor k a b,fun _ hs hg hw =>
    ⟨k,fun _ h => hk (boot_resident hs) h,C.storage_bound k hg hw⟩⟩

end Controller
end LinearQFT.Control
