import UnitaryQFT.Printer.Machine

/-! All inputs of a family share one program. The scale p is the logarithm of the short width. A budget of g permits g+1 groups of polynomially many steps in p, including when a group has no output. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

structure Frame where
  Ix : Type
  p : Ix → ℕ
  input : Ix → Cell
  bank : Ix → Bank

instance : CoeSort Frame Type := ⟨Frame.Ix⟩

def units (S : Frame) (d : ℕ) (i : S) := (S.p i + 2)^d
def Budget (S : Frame) (g t : S → ℕ) : Prop :=
  ∃ d : ℕ, ∀ i, t i ≤ (g i + 1)*units S d i
abbrev Tiny (S : Frame) (t : S → ℕ) := Budget S (fun _ => 0) t

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}

theorem units.pos (i : S) : 0 < units S d i := by unfold units; positivity

theorem units.mono (h : d ≤ e) (i : S) : units S d i ≤ units S e i :=
  Nat.pow_le_pow_right (by omega) h

theorem units.double (i : S) : units S d i + units S d i ≤ units S (d+1) i := by
  rw [←mul_two,units,units,pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

variable {t : S → ℕ}

theorem tiny_iff : Tiny S t ↔ ∃ d, ∀ i, t i ≤ units S d i := by
  simp [Tiny,Budget]

theorem Budget.le (u : Budget S g x) (h : ∀ i, y i ≤ x i) : Budget S g y := by
  obtain ⟨d,u⟩ := u
  exact ⟨d,fun i => (h i).trans (u i)⟩

theorem Budget.mono (u : Budget S g x) (w : ∀ i, g i ≤ h i) : Budget S h x := by
  obtain ⟨d,u⟩ := u
  exact ⟨d,fun i => (u i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (w i)))⟩

theorem Budget.add (u : Budget S g x) (v : Budget S g y) :
    Budget S g (fun i => x i + y i) := by
  obtain ⟨d,u⟩ := u
  obtain ⟨e,v⟩ := v
  refine ⟨max d e+1, fun i => ?_⟩
  apply (Nat.add_le_add (u i) (v i)).trans
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add (units.mono (le_max_left ..) _)
    (units.mono (le_max_right ..) _)).trans (units.double i))

theorem Budget.const (S : Frame) (g : S → ℕ) (n : ℕ) : Budget S g (fun _ => n) := by
  refine ⟨n,fun i => ?_⟩
  exact ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left (by omega) _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (g i)))

theorem Budget.inc (u : Budget S g x) : Budget S g (fun i => x i+1) :=
  u.add (.const ..)

theorem Budget.id (S : Frame) (g : S → ℕ) : Budget S g g :=
  ⟨0,fun i => by simp [units]⟩

theorem Budget.same (h : ∀ i, x i ≤ g i) : Budget S g x := (Budget.id S g).le h

theorem Budget.scale (u : Tiny S x) (g : S → ℕ) : Budget S g x :=
  u.mono (fun _ => zero_le _)

theorem Budget.product (u : Budget S g x) (v : Tiny S y) :
    Budget S g (fun i => x i * y i) := by
  obtain ⟨d,u⟩ := u
  obtain ⟨e,v⟩ := tiny_iff.mp v
  refine ⟨d+e,fun i => (Nat.mul_le_mul (u i) (v i)).trans_eq ?_⟩
  rw [units,units,units,pow_add,mul_assoc]

theorem Tiny.const (S : Frame) (k : ℕ) : Tiny S (fun _ => k) := Budget.const ..

theorem Tiny.p (S : Frame) : Tiny S S.p :=
  tiny_iff.mpr ⟨1,fun i => by simp [units]⟩

theorem Tiny.pow (u : Tiny S x) (d : ℕ) : Tiny S (fun i => x i ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using Tiny.const S 1
  | succ d ih => simpa only [pow_succ] using ih.product u

theorem Budget.compose (u : Budget S h x) (v : Budget S g h) : Budget S g x := by
  obtain ⟨d,u⟩ := u
  exact (v.inc.product (tiny_iff.mpr ⟨d,fun _ => le_rfl⟩ : Tiny S (units S d))).le u

end UnitaryQFT.Preprocessing.Wired.Printer
