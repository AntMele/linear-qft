import LinearQFT.BitCode.Address

/-! The low field gives the local check. The middle field is the endpoint and the high field selects the walk. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Lookup
open Expanders Block

variable (K : Seed) {p : ℕ}

def localCheck (q : Tag K.r) : ℕ :=
  (finProdFinEquiv (q.2.2,K.table (q.1,q.2.2))).val

def high {r : ℕ} (q : Tag r) : ℕ := q.2.1.val

theorem width : 32 * bins K.r = 2^(96*K.r-7) := by
  have := K.positive
  rw [bins,show (32 : ℕ) = 2^5 by decide,← pow_add]
  congr 1; omega

theorem check_lt (q : Tag K.r) : localCheck K q < 2^(96*K.r-7) := by
  rw [← width]
  exact (finProdFinEquiv (q.2.2,K.table (q.1,q.2.2))).isLt

def rowBits (z : Column p K.r) (a : Expanders.Port) :=
  pad (96*K.r-7) (localCheck K (z.2,a)) ++
    (pad (p*2) (pointIndex p (endpoint a.1 z)).val ++ pad 5 a.1.val)

theorem row_length (z : Column p K.r) (a : Expanders.Port) :
    (rowBits K z a).length = 96*K.r-7+(p*2+5) := by simp [rowBits]

theorem row_value (z : Column p K.r) (a : Expanders.Port) :
    val (rowBits K z a) = (rightIndex p K.r (K.edge z a)).val := by
  rw [rowBits,val_append,val_append,pad_len,pad_len,
    val_pad (check_lt K (z.2,a)),val_pad (pointIndex p (endpoint a.1 z)).isLt,
    val_pad (show a.1.val < 2^5 from a.1.isLt),← width]
  rfl

end Lookup

end LinearQFT.BitCode
