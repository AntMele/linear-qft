import LinearQFT.Control.Size

/-!
The uniform controller is a finite object. Its input is just n.
Graph construction has its own bit cost. For the other operations we
charge for the full width of a word throughout, even in small loops.
-/

noncomputable section
namespace LinearQFT.Control
open Uniform Factory Scaling Assembly Blocks

structure Controller where
  header : Header
  script : Script

namespace Controller

variable (C : Controller)

def traces (n : ℕ) := C.script.paths (C.header.boot n)

def steps (n : ℕ) := C.header.steps n + C.script.steps (C.header.boot n)

def wordBits (n : ℕ) :=
  C.header.scalar*(bits n+1) + C.script.wordBits (C.header.boot n)

def time (n : ℕ) := C.header.work n + C.steps n*(64*C.wordBits n)

theorem word_bound (H : Header) (k : Script) :
    ∃ c : ℕ, ∀ n : ℕ, (H.boot n).Fits 2 → (Controller.mk H k).wordBits n ≤ c*bits n := by
  obtain ⟨b,hb⟩ := k.word_bound 2
  refine ⟨2*H.scalar+b*(H.field+1),?_⟩
  intro n hn
  have he : (H.boot n).width = H.field * bits n := rfl
  have hu : (H.boot n).width+1 ≤ (H.field+1)*bits n := by
    rw [add_mul,one_mul,he]
    have := bits_one n
    omega
  rw [wordBits,add_mul,mul_assoc b]
  refine Nat.add_le_add ?_ ((hb _ hn).trans (Nat.mul_le_mul_left b hu))
  have := Nat.mul_le_mul_left H.scalar (bits_one n)
  dsimp only
  nlinarith

theorem time_bound {n a b c : ℕ} (hw : C.wordBits n ≤ a*bits n)
    (hs : C.steps n ≤ b*n) (hg : C.header.work n ≤ c*n*bits (bits n)) :
    C.time n ≤ (c+b*(64*a))*n*bits n := by
  have he := hg.trans (Nat.mul_le_mul_left _ (bits_self (bits_pos _)))
  rw [time]
  refine (Nat.add_le_add he (Nat.mul_le_mul hs (Nat.mul_le_mul_left 64 hw))).trans ?_
  exact le_of_eq (by ring)

end Controller

variable (S : Setup) (E : Decoder.Explicit S.family)

/-- The script and all constants precede the quantifier over n. For each
n we generate precisely the traces of the physical schedule. The time
bound includes preprocessing, addressing and outcome-dependent operations. -/
theorem generate (d : ℕ) :
    ∃ (C : Controller) (a b c : ℕ), C.header = Header.ofSetup S E d ∧
      ∀ (n : ℕ) (hn : 0 < n), bits n^2 ≤ n →
      bits n^3 ≤ n → bits n^(E.polyDegree+1) ≤ n →
      C.traces n = instructions S E d n hn ∧ C.wordBits n ≤ a*bits n ∧
      C.steps n ≤ b*n ∧ C.time n ≤ c*n*bits n := by
  obtain ⟨k,j,hj⟩ := Plan.drive S.family.d S.band S.family.D
  let H := Header.ofSetup S E d
  let C := Controller.mk H k
  let b := (3*H.scalar+80) + j*(stepFactor (factor S d)+1)
  obtain ⟨a,ha⟩ := Controller.word_bound H k
  refine ⟨C,a,b,classicalFactor E (factor S d)+b*(64*a),rfl,?_⟩
  intro n hn h2 h3 he
  have hu := hj (Plan.ofSetup S E d hn h2)
  rw [Plan.input_eq] at hu
  have hw : C.wordBits n ≤ a*bits n := ha n (Plan.input_fits S E d hn h2)
  have hc : C.steps n ≤ b*n := by
    unfold b
    rw [Controller.steps,add_mul,mul_assoc j]
    refine Nat.add_le_add (H.steps_le hn) (hu.2.trans (Nat.mul_le_mul_left _ ?_))
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Plan.total S E d hn h2 h3) hn
  exact ⟨hu.1,hw,hc,C.time_bound hw hc (Header.work_le S E d hn h2 he)⟩

end LinearQFT.Control
