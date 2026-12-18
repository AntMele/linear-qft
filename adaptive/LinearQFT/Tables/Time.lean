import LinearQFT.Tables.Build

/-!
Cost of expanding the externally supplied columns and enumerating the
actual network. The table builder runs at p=1. The stored graph is
independent of the number of bits in a syndrome word.
-/

namespace LinearQFT.DecodeRAM
open Decoder Decoder.Graph RAM

variable {m h t p d D : ℕ} {a : Mem} {G : Graph m h}

theorem build_ops (h p d D : ℕ) :
    build.ops (shape (4*h) h p d D) = 59 + 437*h + 764*h*d + 336*h*d*D := by
  simp only [build,expand,writeCol,colAddress,checkAddress,offset4,populate,rows, near,gather,
    columnScan,rowScan, addRow, push, fresh,lengthAt,addLast,Cmd.tab,Cmd.ops, Expr.ops,size_eq,size]
  ring

def buildFactor (d D : ℕ) := (496 + 764*d + 336*d*D) * (64 * (bits (capFactor d D)+1))

theorem build_time (hh : 0 < h) :
    build.bitOps (shape (4*h) h 1 d D) ≤ buildFactor d D * (4*h) * bits (4*h+2) := by
  have he : build.ops (shape (4*h) h 1 d D) ≤ (496 + 764*d + 336*d*D) * (4*h) := by
    rw [build_ops]; nlinarith [Nat.zero_le (h*d*D)]
  have ht := length_bound (d := d) (D := D) hh (le_refl 1)
  rw [mul_one] at ht
  refine (Nat.mul_le_mul he (Nat.mul_le_mul_left 64 ht)).trans ?_
  unfold buildFactor; exact le_of_eq (by ring)

/-- No sorting or searching is performed by this enumeration. -/
def listing (m d : ℕ) (a : Mem) : List (ℕ × ℕ) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange d).map fun k => (i.val, a .col i.val k.val)

def pairIndex (e : Edge m h) := (e.1.val,e.2.val)

theorem listing_spec (ht : Tables G a) (hr : G.Regular d) :
    listing m d a = G.interactions.map pairIndex := by
  rw [listing,interactions,List.map_flatMap]
  apply congrArg (fun f => (List.finRange m).flatMap f)
  funext i
  apply List.ext_getElem
  · simp [hr i]
  intro k hk hk'
  have hu := (hasSet_iff _ _).mp (ht.col i)
  have he : k < ((G.col i).sort (· ≤ ·)).length := by simpa using hk'
  simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast,pairIndex]
  simpa using hu k he

/-- Two single-word loop counters, one indexed read and two output words
per edge. The network applies the list from the end, which can equally be
enumerated by decrementing both counters. -/
def listBits (m d : ℕ) (a : Mem) :=
  64 * (m + (listing m d a).length + 1) * (bits (m+2) + bits d)

theorem listing_length (ht : Tables G a) (hr : G.Regular d) :
    (listing m d a).length = d*m := by
  rw [listing_spec ht hr,List.length_map,interaction_count hr]

theorem listing_time (ht : Tables G a) (hr : G.Regular d) (hm : 0 < m) :
    listBits m d a ≤ (64 * (2+d) * (1+bits d)) * m * bits (m+2) := by
  rw [listBits,listing_length ht hr]
  have hx : m + d*m + 1 ≤ (2+d)*m := by nlinarith
  have hy : bits (m+2) + bits d ≤ (1+bits d)*bits (m+2) := by
    nlinarith [Nat.le_mul_of_pos_right (bits d) (bits_pos (m+2))]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hx) hy).trans ?_
  exact le_of_eq (by ring)

end LinearQFT.DecodeRAM
