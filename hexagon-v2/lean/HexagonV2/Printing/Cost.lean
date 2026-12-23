import HexagonV2.Printing.Writer
import UnitaryQFT.Listing.Meter

/-!
# Output bits and writing time

The cost is measured from the binary addresses of an existing list.
It includes preparing the clock, even when the circuit is empty.
We impose no cost assumption on how the circuit was found.
-/

namespace HexagonV2.Printing
open UnitaryQFT.Preprocessing

variable {w n m a b c N t : ℕ}

/-- The factor depends only on the common linear bound on the number
of wires and instructions. -/
def factor (c : ℕ) := 1+2*((1+4*c)*(c+1))

def limit (c N : ℕ) := factor c * (N * Nat.clog 2 (2*N))

/-- The asymmetric form separates the bits of precision from the size
of the transform. A zero precision parameter is allowed. -/
theorem split_bound (c : ℕ) (hn : 0 < n) (m : ℕ) :
    limit c (n+m) ≤ (factor c * stretch 1 2) * (n * digits n + m * digits m) := by
  change factor c * ((n+m)*digits (n+m)) ≤ _
  rw [mul_assoc (factor c)]
  apply Nat.mul_le_mul_left
  by_cases hm : 0 < m
  · have h := quasi_split 1 hn hm (show n+m ≤ 1*(n+m) by omega)
    simpa only [quasi,pow_one,mul_one] using h
  · rw [show m = 0 by omega,add_zero,zero_mul,add_zero]
    exact Nat.le_mul_of_pos_left _ (by decide)

/-- This applies in particular to exponential accuracy (m = n)
and to inverse polynomial accuracy (m logarithmic in n). -/
theorem linear_precision {k : ℕ} (c : ℕ) (hn : 0 < n) (hm : m ≤ k*n) :
    limit c (n+m) ≤ factor c * stretch 1 (k+1) * (n * digits n) := by
  have h := quasi_scale 1 hn (show n+m ≤ (k+1)*n by rw [add_mul]; omega)
  change factor c * ((n+m)*digits (n+m)) ≤ _
  rw [mul_assoc (factor c)]
  apply Nat.mul_le_mul_left
  simpa only [quasi,pow_one] using h

theorem payload_steps (gs : List (Gate w)) :
    Listing.serialize gs ≤ (encode gs).length := by
  rw [Listing.serialize,encode,List.length_append,header_length]
  split
  · subst w
    simp [digits]
  · omega

theorem cost_bound (hN : 0 < N) (hw : w ≤ c*N) (gs : List (Gate w))
    (hg : gs.length ≤ c*N) : (encode gs).length ≤ limit c N := by
  have hp := digits_pos hN
  have hd : 1 ≤ (c+1)*digits N := Nat.mul_pos (Nat.succ_pos c) hp
  have h := Listing.serialize_bound gs (digits_scale hN hw) hd
  have hg' : 1+4*gs.length ≤ (1+4*c)*N := by
    rw [add_mul,one_mul,mul_assoc]
    omega
  have hs : Listing.serialize gs ≤ (1+4*c)*(c+1)*(N*digits N) :=
    h.trans ((Nat.mul_le_mul_right _ hg').trans_eq (by ring))
  have he : (encode gs).length ≤ 1 + 2*Listing.serialize gs := by
    rw [encode,List.length_append,header_length,Listing.serialize]
    split <;> omega
  apply he.trans
  change _ ≤ (1+2*((1+4*c)*(c+1)))*(N*digits N)
  rw [add_mul,one_mul,mul_assoc 2]
  exact Nat.add_le_add (Nat.mul_pos hN hp) (Nat.mul_le_mul_left _ hs)

/-- Both representations of a given numbered circuit. With known
wire count the existing payload suffices. The complete stream includes
a header and decodes to the width and the list together. -/
structure Emission (gs : List (Gate w)) (payload : List Bool) (bound : ℕ) : Prop where
  payload_eq : payload = Binary.write gs
  read : Binary.decode w payload = some gs
  payloadTime : ∀ t, Emit.run t (Emit.boot gs) = Emit.done payload.reverse ↔
    digits w + payload.length ≤ t
  payloadBound : digits w + payload.length ≤ bound
  recover : decode (encode gs) = some ⟨w,gs⟩
  time : ∀ t, Writer.run t (Writer.boot gs) = Writer.done (encode gs).reverse ↔
    (encode gs).length ≤ t
  size : (encode gs).length ≤ bound

theorem emit (hN : 0 < N) (hw : w ≤ c*N) (gs : List (Gate w)) (hg : gs.length ≤ c*N) :
    Emission gs (Binary.write gs) (limit c N) := by
  have hc := cost_bound hN hw gs hg
  exact ⟨rfl,Binary.decode_write gs,Emit.first_halt gs,(payload_steps gs).trans hc,
    roundtrip gs,Writer.first_halt gs,hc⟩

namespace Emission

variable {gs : List (Gate w)} {bs : List Bool}

theorem length (h : Emission gs bs a) : bs.length ≤ a :=
  (Nat.le_add_left _ _).trans h.payloadBound

theorem finish (h : Emission gs bs a) :
    Writer.run a (Writer.boot gs) = Writer.done (encode gs).reverse :=
  (h.time a).mpr h.size

theorem finish_payload (h : Emission gs bs a) :
    Emit.run a (Emit.boot gs) = Emit.done bs.reverse :=
  (h.payloadTime a).mpr h.payloadBound

theorem mono (h : Emission gs bs a) (hab : a ≤ b) : Emission gs bs b :=
  ⟨h.payload_eq,h.read,h.payloadTime,h.payloadBound.trans hab,h.recover,h.time,h.size.trans hab⟩

end Emission

end HexagonV2.Printing
