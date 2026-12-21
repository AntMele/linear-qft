import UnitaryQFT.Encoding.CompareCounts
import UnitaryQFT.Encoding.SparseDraw

/-!
The sparse sampler places its selected bits at the high end of the
uniform word. We verify its exact convention as well. If the high d
bits form a run of ones, their value in the full M-bit register is
T = 2^M - 2^(M-d). The test on the high d random bits therefore
accepts precisely when x + 2^M + 3T is less than 2^(M+2).
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix

variable {M d k : ℕ}

def hiMask (M : ℕ) (u : Bits M) : Word (M+3) :=
  (bitsEquiv _).symm fun i => if h : i.val < M then u (Fin.rev ⟨i.val,h⟩) else false

theorem hiMask_proj (M : ℕ) : Projection (hiMask M) := by
  intro i
  change Fin (M+3) at i
  have he (x : Bits M) : atBit (hiMask M x) i =
      if h : i.val < M then x (Fin.rev ⟨i.val,h⟩) else false :=
    congrFun ((bitsEquiv (M+3)).apply_symm_apply _) i
  by_cases h : i.val < M
  · exact .inr ⟨(Fin.rev ⟨i.val,h⟩,()),fun x => by rw [he,dif_pos h];rfl⟩
  · exact .inl ⟨false,fun x => by rw [he,dif_neg h]⟩

theorem hiMask_value (M d : ℕ) : hiMask M (thermometer M d) =
    ((2^M-2^(M-d) : ℕ) : Word (M+3)) := by
  have he : 2^M - 2^(M-d) = (2^(min d M)-1)*2^(M-d) := by
    rw [Nat.sub_mul,← pow_add,show min d M + (M-d) = M by omega,one_mul]
  apply (bitsEquiv (M+3)).injective
  funext i
  rw [hiMask,Equiv.apply_symm_apply,bitsEquiv_apply,bit_cast _ i.isLt,he,
    Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  split <;> simp [thermometer,Fin.val_rev] <;> omega

def leading (d : ℕ) (x : Word M) : Bool :=
  Sparse.compareBits d ⟨x.val,ZMod.val_lt x⟩

theorem leading_iff (d : ℕ) (x : Word M) :
    leading d x = decide (x.val < 3*2^(M-d)) := by
  change decide (x.val / 2^(M-d) < 3) = _
  simp [Nat.div_lt_iff_lt_mul (show 0 < (2:ℕ)^(M-d) by positivity)]

def compareAdd (M : ℕ) (z : Bits M × Word M) :=
  let t := hiMask M z.1
  ((z.2.val : Word (M+3)) + (2^M : Word (M+3))) + ((t+t)+t)

theorem compareAdd_bit (d : ℕ) (x : Word M) :
    bit (compareAdd M (thermometer M d,x)) (M+2) = !(leading d x) := by
  let T := 2^M - 2^(M-d)
  let A := x.val + 2^M + (T+T+T)
  have he : compareAdd M (thermometer M d,x) = (A : Word (M+3)) := by
    dsimp only [compareAdd]
    rw [hiMask_value]
    unfold A T
    push_cast
    rfl
  have hm : 2^(M-d) ≤ (2:ℕ)^M := Nat.pow_le_pow_right (by decide) (by omega)
  have hx := ZMod.val_lt x
  have hh : (2:ℕ)^(M+2) = 2^M * 4 := by rw [pow_add];norm_num
  rw [he,bit_cast _ (by omega),leading_iff]
  by_cases h : x.val < 3*2^(M-d)
  · rw [decide_eq_true h,Nat.testBit_lt_two_pow (by unfold A T; omega)]
    rfl
  · have hl : A - 2^(M+2) < 2^(M+2) := by unfold A T; omega
    have hu : A = 2^(M+2) + (A-2^(M+2)) := by unfold A T;omega
    rw [hu,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hl,decide_eq_false h]

theorem compareAdd_compute (M : ℕ) :
    Computes (compareAdd M) (4*addBudget (M+3)) := by
  have ht := (hiMask_proj M).comp (Projection.fst (B := Word M))
  have ha := sum_words ((Projection.widen M (M+3)).comp (Projection.snd (A := Bits M)))
    (Projection.const (2^M : Word (M+3)))
  have hb := ((sum_words ht ht).pair (Computes.proj ht)).seq
    (sum_words Projection.fst Projection.snd)
  exact ((ha.pair hb).seq (sum_words Projection.fst Projection.snd)).mono (by omega)

variable {X : Type} [Reg X] {c g : ℕ}

theorem leading_compute {h : X → Counts M} {x : X → Word M}
    (hc : Computes h c) (hx : Computes x g) :
    Computes (fun z => !(leading ((h z).1 - (h z).2).val (x z))) (c+g+1041*M+2414) := by
  have hp := ((hc.seq (countLength_compute M)).pair hx).seq (compareAdd_compute M)
  have he : Projection (fun t : Word (M+3) => bit t (M+2)) :=
    fun _ => .inr ⟨⟨M+2,by omega⟩,fun _ => rfl⟩
  have hh := hp.map he
  simp only [countLength,compareAdd_bit] at hh
  exact hh.mono (by unfold addBudget;omega)

theorem leading_reject (M : ℕ) :
    Reversible 3 (fun z : (Counts M × Word M) × Bool =>
      (z.1,z.2 ^^ !(leading (z.1.1.1-z.1.1.2).val z.1.2)))
      (1041*M+2415) (1041*M+2415) := by
  have h := leading_compute (M := M) (Computes.proj Projection.fst)
    (Computes.proj Projection.snd)
  rw [show 1041*M+2415 = 1 + (0+0+1041*M+2414) by omega]
  apply h _ id (Projection.self _) Bool (fun _ q b => b ^^ q) 1
  intro D _ _ _ _ q _ hq
  exact (bit_control (f := q) (hq ())).mono le_rfl (by decide)

theorem leading_exact (x : Counts M) (r : Word M) (hw : x.2.val ≤ x.1.val) :
    (!(leading (x.1-x.2).val r)) = !(Sparse.compareBits (x.1.val-x.2.val) ⟨r.val,ZMod.val_lt r⟩) := by
  rw [ZMod.val_sub hw]
  rfl

end UnitaryQFT.Encoding
