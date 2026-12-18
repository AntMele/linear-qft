import LinearQFT.Memory.Cost

/-! Entry point used by both the controller and the addressed circuit. -/

namespace LinearQFT.DecodeRAM
open Factory Resource

variable {p h : ℕ}

def compactCompute (a : Mem) (d D : ℕ) (o : Checks p h) : Batch p (4*h) :=
  Compact.packed (Compact.grid h d D a) o

theorem compactCompute_eq (C : Decoder.Code h) {a : Mem} (ht : Tables C.graph a)
    (o : Checks p h) : compactCompute a C.d C.D o = estimate C o :=
  (Compact.packed_eq C ht o).trans (compute_eq C ht o)

end LinearQFT.DecodeRAM
