import LinearQFT.Control.Pass

/-!
The controller stores two consecutive words per pair. The stack
contains classical outcomes and never the hidden state labels.
-/

namespace LinearQFT.Control
open Resource Factory

variable {p m : ℕ}

def packPair (z : Pair p) : ℕ → ℕ
  | 0 => z.1.val
  | 1 => z.2.val
  | _ => 0

def packRow (z : Wires p m) (i : ℕ) :=
  if h : i / 2 < m then packPair (z ⟨i/2,h⟩) (i%2) else 0

def unpack (p m : ℕ) (u : ℕ → ℕ) : Wires p m :=
  fun i => (↑(u (2*i.val)),↑(u (2*i.val+1)))

theorem even_get (z : Wires p m) (i : Fin m) : packRow z (2*i.val) = (z i).1.val := by
  simp [packRow,i.isLt,packPair]

theorem odd_get (z : Wires p m) (i : Fin m) : packRow z (2*i.val+1) = (z i).2.val := by
  have he : (2*i.val+1)/2 = i.val := by omega
  have hf : (2*i.val+1)%2 = 1 := by omega
  simp [packRow,he,hf,i.isLt,packPair]

@[simp] theorem unpack_pack (z : Wires p m) : unpack p m (packRow z) = z := by
  funext i
  simp [unpack,even_get,odd_get]

theorem pair_lt (z : Pair p) (j : ℕ) : packPair z j < 2^p := by
  match j with
  | 0 => exact ZMod.val_lt z.1
  | 1 => exact ZMod.val_lt z.2
  | _+2 => exact Nat.two_pow_pos _

theorem packed_lt (z : Wires p m) (j : ℕ) : packRow z j < 2^p := by
  rw [packRow]; split
  · exact pair_lt _ _
  · exact Nat.two_pow_pos _

theorem packed_support (z : Wires p m) {i : ℕ} (hi : 2*m ≤ i) : packRow z i = 0 := by
  rw [packRow,dif_neg (by omega)]

variable {X : Type} {s : Scope X} {n a : X → ℕ}

def after (s : Scope X) (r : X → ℕ → ℕ) : Scope X := fun i => (s i).push (r i)

theorem top (s : Scope X) (r : X → ℕ → ℕ) (i : ℕ) :
    Known (after s r) (fun x => r x i) :=
  ⟨.load 0 (.lit i),fun _ => rfl⟩

theorem packed_values (s : Scope X) (z : ∀ i, Wires (a i) (n i)) :
    let t := loop (after s (fun i => packRow (z i))) n
    Known t (fun i => (z i.1 i.2).1.val) ∧ Known t (fun i => (z i.1 i.2).2.val) := by
  intro t
  have hi := Known.index (after s (fun i => packRow (z i))) n
  exact ⟨(hi.double.load 1).change (fun j => even_get (z j.1) j.2),
    (hi.double.succ.load 1).change (fun j => odd_get (z j.1) j.2)⟩

end LinearQFT.Control
