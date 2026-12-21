import UnitaryQFT.Encoding.GroupBits

/-!
Count the nonzero groups in the decoded panel and the individual ones in
its literal bits. The two counters give the probability exponent and the
support bound of Appendix J. Each counter uses d-bit words. Its value
is exact whenever the target count is below 2^d.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset

namespace Computes

variable {X I : Type} [Reg X] [Fintype I] [DecidableEq I] {d g h : ℕ}

theorem plusWords {f u : X → Word d} (hf : Computes f g) (hu : Computes u h) :
    Computes (fun x => f x + u x) (g+h+addBudget d) :=
  (hf.pair hu).seq (sum_words Projection.fst Projection.snd)

private theorem constant_if (c : Word d) : Projection (fun b : Bool => if b then c else 0) := by
  intro i
  cases h : atBit c i
  · left
    refine ⟨false,?_⟩
    rintro (_|_)
    · simp
    · exact h
  · right
    refine ⟨(),?_⟩
    rintro (_|_)
    · simp
    · exact h

theorem weightedCount {f : X → I → Bool} (hf : ∀ i, Computes (fun x => f x i) g)
    (c : Word d) :
    Computes (fun x => ∑ i, if f x i then c else 0) (Fintype.card I*(g+addBudget d)) := by
  have aux (S : Finset I) :
      Computes (fun x => ∑ i ∈ S, if f x i then c else 0) (S.card*(g+addBudget d)) := by
    induction S using Finset.induction_on with
    | empty => simpa using proj (Projection.const (A := X) (0:Word d))
    | @insert i S hi ih =>
      have he := ((hf i).map (constant_if c)).plusWords ih
      rw [card_insert_of_notMem hi,Nat.succ_mul,show S.card*(g+addBudget d)+(g+addBudget d) =
        g+S.card*(g+addBudget d)+addBudget d by omega]
      simpa only [sum_insert hi] using he
  simpa using aux univ

end Computes

namespace Sparse

variable {n k d : ℕ}

private theorem compute_nonblank (k : ℕ) :
    Computes (fun x : Bits k => decide (x ≠ blank)) (56*k+5) := by
  have hp (i : Fin k) : Projection (fun x : Bits k => x i) :=
    fun t => .inr ⟨(i,t),fun _ => rfl⟩
  have he := (Computes.every (f := fun x : Bits k => fun i => !(x i))
    (fun i => (Computes.proj (hp i)).negate)).negate
  convert he using 1
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp [blank,funext_iff]
  · rw [Fintype.card_fin];omega

def exponent (a : ℕ) (x : Panel n k) : ℕ := a + n + k * active x

theorem exponent_eq {a : ℕ} (x : Key a n k) : exponent a x.2 = weight x := rfl

theorem compute_exponent (a n k d : ℕ) :
    Computes (fun x : Panel n k => (exponent a x : Word d))
      (n*(56*k+5+addBudget d)+addBudget d) := by
  have hp (i : Fin n) : Projection (fun x : Panel n k => x i) :=
    fun j => .inr ⟨(i,j),fun _ => rfl⟩
  have hc := Computes.weightedCount (f := fun x : Panel n k => fun i => decide (x i ≠ blank))
    (fun i => (compute_nonblank k).pre (hp i)) (k:Word d)
  have he := (Computes.proj (Projection.const (A:=Panel n k) ((a+n : ℕ):Word d))).plusWords hc
  rw [zero_add,Fintype.card_fin] at he
  convert he using 1
  funext x
  simp only [exponent,active,decide_eq_true_eq,Nat.cast_add,Nat.cast_mul]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (k:Word d)]

theorem compute_ones (n k d : ℕ) :
    Computes (fun x : Panel n k => (ones x : Word d)) (n*k*addBudget d) := by
  have hp (i : Fin n × Fin k) : Projection (fun x : Panel n k => x i.1 i.2) :=
    fun t => .inr ⟨(i.1,i.2,t),fun _ => rfl⟩
  have he := Computes.weightedCount (f := fun x : Panel n k => fun i : Fin n × Fin k => x i.1 i.2)
    (fun i => Computes.proj (hp i)) (1:Word d)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,zero_add] at he
  convert he using 1
  funext x
  rw [ones,Nat.cast_sum,Fintype.sum_prod_type]
  simp


abbrev Report (n k d : ℕ) := (Panel n k × Bool) × Word d × Word d

def inspect (a d : ℕ) (b : Flags n k) : Report n k d :=
  (unpack b,(exponent a (readGroups b) : Word d),(ones (readGroups b) : Word d))

def countBudget (n k d : ℕ) :=
  107*n*(k+1) + (n*(56*k+5+addBudget d)+addBudget d+n*k*addBudget d)

theorem compute_inspect (a n k d : ℕ) :
    Computes (inspect (n:=n) (k:=k) a d) (countBudget n k d) := by
  have hh := ((compute_exponent a n k d).pair (compute_ones n k d)).pre
    (Projection.fst (B:=Bool))
  have hi := (Computes.proj (Projection.self (Panel n k × Bool))).pair hh
  rw [zero_add] at hi
  exact (compute_unpack n k).seq hi

/-- XOR the panel, validity and both counters into four targets. Taking d
logarithmic in the seed length gives a linear-times-logarithmic bound. -/
theorem inspect_gates (a n k d : ℕ) :
    let g := 200*(n+1)*(k+1)*(d+1)
    Reversible 3 (write (inspect (n:=n) (k:=k) a d)) g g := by
  have h : Reversible 3 (write (inspect (n:=n) (k:=k) a d))
      (width (Report n k d)+countBudget n k d) (width (Report n k d)+countBudget n k d) :=
    copy_compute (compute_inspect a n k d)
  have hc : width (Report n k d)+countBudget n k d ≤ 200*(n+1)*(k+1)*(d+1) := by
    simp only [Report,Panel,Bits,width_prod,width_word,width_array,width_bool,
      Fintype.card_fin,countBudget,addBudget]
    ring_nf
    omega
  exact h.mono hc hc

theorem inspect_zero (a d : ℕ) (b : Flags n k) :
    write (inspect a d) (b,zeros (Report n k d)) = (b,inspect a d b) :=
  write_zero _ _

/-- No overflow for any seed, even one whose validity bit rejects it. -/
theorem inspect_exact {a : ℕ} (b : Flags n k) (hd : a+n+k*n < 2^d) :
    (inspect a d b).1 = (readGroups b,decide (clean b)) ∧
    (inspect a d b).2.1.val = exponent a (readGroups b) ∧
    (inspect a d b).2.2.val = ones (readGroups b) := by
  let x := readGroups b
  have ha : active x ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have he : exponent a x < 2^d :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left k ha) _) hd
  have ho : ones x ≤ n*k := by
    refine le_trans (sum_le_sum (g:=fun _ => k) ?_) ?_
    · intro i _
      exact (card_le_univ _).trans_eq (Fintype.card_fin k)
    · simp
  have hc : ones x < 2^d := by rw [Nat.mul_comm n k] at ho;omega
  exact ⟨rfl,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt he),
    (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hc)⟩

end Sparse
end UnitaryQFT.Encoding
