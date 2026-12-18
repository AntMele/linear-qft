import LinearQFT.External.Expanders

/-!
For a requested threshold t and the first allowed size m ≥ t, the
precomputation makes at most t+1 dimension queries and (m/4)d single-entry
queries. The conversion program accounts separately for the four copies,
the padded rows, the transpose and the two-step neighborhoods.
-/

namespace LinearQFT.Decoder.Explicit
open DecodeRAM

variable {A : Family} (E : Explicit A)

def overhead (A : Family) := bits (A.batch 0 + A.ratio + 2) + bits A.d + 2

/-- A conservative per-query allowance. It includes the preparation and
reading of the binary input and output tapes, finite-control simulation,
and arithmetic on the size parameters. A quadratic allowance is enough
even with a bit-by-bit simulation of a step counter. -/
def queryTime (H : ℕ) :=
  (1024*(E.degree+1)) * (polyCost E.C E.degree H + bits (H+2) + overhead A)^2

def graphTime (t : ℕ) :=
  let h := A.size (A.pick t)
  (t + 1 + h*A.d) * E.queryTime (upper A t) + build.bitOps (shape (4*h) h 1 A.d A.D)

def polyDegree := 2*(E.degree+1)

def queryFactor :=
  let L := overhead A
  (1024*(E.degree+1)) * (E.C*L^E.degree + L + L)^2

def factor := (2+A.d)*E.queryFactor + buildFactor A.d A.D

theorem upper_bits (t : ℕ) :
    bits (upper A t + 2) ≤ overhead A * bits (A.batch (A.pick t)+2) := by
  let m := A.batch (A.pick t)
  let c := A.batch 0 + A.ratio + 2
  have ht : t ≤ m := A.pick_lower t
  have he : upper A t + 2 ≤ c * (m+2) := by
    unfold c upper
    nlinarith [Nat.mul_le_mul_left A.ratio ht]
  have hl := (bits_mono he).trans (bits_mul _ _)
  have hc : bits c + 1 ≤ overhead A := by unfold c overhead; omega
  refine hl.trans (le_trans ?_ (Nat.mul_le_mul_right _ hc))
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (bits_pos _)) _

theorem query_bound (t : ℕ) :
    E.queryTime (upper A t) ≤ E.queryFactor * bits (A.batch (A.pick t)+2)^E.polyDegree := by
  let z := bits (A.batch (A.pick t)+2)
  let L := overhead A
  have hz : 1 ≤ z := bits_pos _
  have hb : bits (upper A t+2) ≤ L*z := upper_bits t
  have hstep : polyCost E.C E.degree (upper A t) ≤ E.C*L^E.degree*z^(E.degree+1) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb _).trans ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by omega))
  have hz' : z ≤ z^(E.degree+1) := Nat.le_self_pow (by omega) _
  have hsum : polyCost E.C E.degree (upper A t) + bits (upper A t+2) + L ≤
      (E.C*L^E.degree + L + L) * z^(E.degree+1) := by
    rw [add_mul, add_mul]
    exact Nat.add_le_add (Nat.add_le_add hstep (hb.trans (Nat.mul_le_mul_left _ hz')))
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 2)).trans ?_
  rw [mul_pow,← pow_mul]
  unfold queryFactor polyDegree
  rw [mul_comm 2 (E.degree+1), ← mul_assoc]

theorem graph_time (t : ℕ) :
    E.graphTime t ≤ E.factor * A.batch (A.pick t) * bits (A.batch (A.pick t)+2)^E.polyDegree := by
  let h := A.size (A.pick t)
  let m := A.batch (A.pick t)
  have hh : 0 < h := Nat.zero_lt_of_lt (A.size_gt _)
  have hm : h ≤ m := by unfold m Family.batch h; omega
  have ht : t ≤ m := A.pick_lower t
  have hcalls : t+1+h*A.d ≤ (2+A.d)*m := by nlinarith [Nat.mul_le_mul_right A.d hm]
  have he : bits (m+2) ≤ bits (m+2)^E.polyDegree := Nat.le_self_pow
    (by unfold polyDegree; omega) _
  have hbuild := build_time (d := A.d) (D := A.D) hh
  refine (Nat.add_le_add (Nat.mul_le_mul hcalls (E.query_bound t))
    (hbuild.trans (Nat.mul_le_mul_left _ he))).trans ?_
  unfold factor
  change (2 + A.d) * m * (E.queryFactor * bits (m+2)^E.polyDegree) +
      buildFactor A.d A.D * m * bits (m+2)^E.polyDegree ≤
    ((2+A.d)*E.queryFactor + buildFactor A.d A.D) * m * bits (m+2)^E.polyDegree
  exact le_of_eq (by ring)

end LinearQFT.Decoder.Explicit
