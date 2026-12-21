import UnitaryQFT.Listing.Guarantee
import UnitaryQFT.Classical.Emit

/-! Bit accounting for the outer construction. At width D bits,
one record visit pays for at most 32 comparisons, copies, increments,
shifts or additions of D-bit indices, at 32D bit operations each.
The one-time allocation of the address fields permits D such visits.
The cost of constructing the short gate list is separate. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n b w r q L u : ℕ}

/-- A fresh leaf reads the short list, creates the clearing gates
and three CNOTs per reversal pair, and maps the resulting list.
Charge separately for reading, copying and mapping. The backwards
pass reverses the order and uses at most seven physical gates per
original instruction. -/
def leafVisits (P g : ℕ) := 1 + g + 8*P + 3*(g+9*P)

def pairVisits (P g : ℕ) :=
  2*leafVisits P g + (1+7+7)*(g+9*P) + 3*(8*(g+9*P))

/-- The scan visits each nonfinal pair once. The second term in
the recursion is a tail on the remaining blocks, with no traversal
of its output by any earlier layer. -/
def visits (P g : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 | 2 => leafVisits P g
  | a+3 => pairVisits P g + visits P g (a+2)

theorem scan_bound (P g L : ℕ) :
    visits P g L ≤ calls L * pairVisits P g := by
  induction L with
  | zero => simp [visits]
  | succ a ih =>
    match a with
    | 0 | 1 =>
      rw [visits,show calls _ = 1 from rfl,one_mul]
      unfold pairVisits
      omega
    | a+2 =>
      rw [visits]
      apply (Nat.add_le_add (le_refl _) ih).trans
      rw [add_comm,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by unfold calls;omega)

/-- Control reads one input record and writes its exact expansion.
Serialization is charged at the proven stopping time of Emit.run. -/
def serialize {q : ℕ} (gs : List (Gate q)) := digits q + (Binary.write gs).length

def addressBits (n P w : ℕ) := digits (n+(P+w)+2)

def work (gs : List (Gate (2*b+w))) (s : Layout b n L) :=
  let v := emit gs s
  let c := Control.withControl v
  let D := addressBits n (2*b) w
  let setup := D + L + 1
  let plain := visits (2*b) gs.length L + 4*n + v.length
  let ctl := 1+v.length+c.length
  (setup+plain+ctl)*(1024*D) + serialize v + serialize c

theorem serialize_spec {q : ℕ} (gs : List (Gate q)) :
    Emit.run (serialize gs) (Emit.boot gs) = Emit.done (Binary.write gs).reverse :=
  Emit.serialize gs

theorem serialize_bound {q : ℕ} (gs : List (Gate q)) {D : ℕ} (hle : digits q ≤ D)
    (hd : 1 ≤ D) : serialize gs ≤ (1+4*gs.length) * D := by
  rw [serialize,Binary.size,add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add hle ((Nat.mul_le_mul_left gs.length (by omega : 2+2*digits q ≤ 4*D)).trans_eq
    (by ring))

def volume (n b L : ℕ) := n + calls L * (2*b)

theorem emit_bound (s : Layout b n L) {G : ℕ} (gs : List (Gate (2*b+w)))
    (hg : gs.length ≤ G*(2*b)) :
    (emit gs s).length ≤ (8*(G+9)+2) * volume n b L := by
  apply (emit_length gs s).trans
  calc
    _ ≤ calls L * (8*(G*(2*b) + 9*(2*b))) + 2*n := by gcongr
    _ = 8*(G+9)*(calls L*(2*b)) + 2*n := by ring
    _ ≤ _ := by
      rw [add_mul (8*(G+9))]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem visit_bound {L : ℕ} (hb : 0 < b) (G : ℕ) {g : ℕ} (hg : g ≤ G*(2*b)) :
    visits (2*b) g L ≤ (50*G+500) * volume n b L := by
  apply (scan_bound _ _ _).trans
  calc
    _ ≤ calls L * ((50*G+500)*(2*b)) := by
      apply Nat.mul_le_mul_left
      unfold pairVisits leafVisits
      nlinarith
    _ = (50*G+500)*(calls L*(2*b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end UnitaryQFT.Preprocessing.Listing
