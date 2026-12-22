import HexagonV2.Arithmetic.Pair

/-!
# Exact sums without overflow

For counting flags we widen both words before combining two groups.
A bit-column identity shows that this preserves the natural-number
sum, rather than only its residue.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

def total (x : Saved s) : ℕ := x.1.val + x.2.val

def amount (i : Fin s) (b : Bool) : ℕ := 2^i.val * b.toNat

theorem decompose (x : Word s) : ∑ i : Fin s, amount i (bit x i) = x.val := by
  refine Eq.trans ?_ (binary_word x)
  apply Finset.sum_congr rfl
  intro i _
  rw [digit_if,bit,amount]
  cases x.val.testBit i.val <;> rfl

theorem raw_sum (x : Triple s) :
    (raw x).1.val + (raw x).2.val * 2 = total x.1 + x.2.val := by
  have hh (i : Fin s) :
      amount i (bit (raw x).1 i) + amount i (bit (raw x).2 i)*2 =
        amount i (bit x.1.1 i) + amount i (bit x.1.2 i) + amount i (bit x.2 i) := by
    have he := raw_bits x i
    change (_,_) = (lowSum (bit x.1.1 i) (bit x.1.2 i) (bit x.2 i),
      carryBit (bit x.1.1 i) (bit x.1.2 i) (bit x.2 i)) at he
    rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2]
    simp only [amount,← Nat.mul_add]
    rw [full_adder]
    ring
  simpa only [Finset.sum_add_distrib,← Finset.sum_mul,decompose,total] using
    Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => hh i)

theorem compress_total (x : Triple s) (h : total x.1 + x.2.val < 2^s) :
    total (compress x) = total x.1 + x.2.val := by
  have he := raw_sum x
  have hm : (raw x).2.val*2 < 2^s := by omega
  change (raw x).1.val + ((raw x).2 * 2).val = _
  rw [show (raw x).2*2 = (((raw x).2.val*2 : ℕ) : Word s) by simp,
    ZMod.val_natCast,Nat.mod_eq_of_lt hm,he]

theorem plus_total (x y : Saved s) (h : total x + total y < 2^s) :
    total (plus (x,y)) = total x + total y := by
  have he := compress_total (x,y.1) (by unfold total at *; dsimp; omega)
  change total (compress (compress (x,y.1),y.2)) = _
  rw [compress_total]
  · change total (compress (x,y.1)) + y.2.val = _
    rw [he]; unfold total; dsimp; omega
  · dsimp only
    rw [he]; unfold total at *; dsimp at *; omega

def widen (n : ℕ) (x : Word s) : Word n := x.val

theorem pick_widen (n s : ℕ) : Pick (widen (s:=s) n) := by
  let p := fun i : Fin n => if h : i.val < s then some (⟨i.val,h⟩ : Fin s) else none
  apply Pick.of_bits (A:=Word s) (B:=Word n) p
  · intro i j k
    unfold p
    split <;> split <;> simp
    intro hi hj
    exact Fin.ext (congrArg (fun x : Fin s => x.val) (hi.trans hj.symm))
  · intro x i
    change bit (x.val : Word n) i.val = ((p i).map (fun j => bit x j.val)).getD false
    rw [bit_cast _ i.isLt]
    change bit x i.val = _
    unfold p
    split
    · rfl
    · rw [bit_high x (by omega)]; rfl

def longer (x : Saved s) : Saved (s+1) := (widen _ x.1,widen _ x.2)

theorem longer_total (x : Saved s) : total (longer x) = total x := by
  have h (u : Word s) : u.val < 2^(s+1) :=
    (ZMod.val_lt u).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [total,longer,widen,ZMod.val_natCast,Nat.mod_eq_of_lt (h x.1),Nat.mod_eq_of_lt (h x.2)]

theorem longer_cost (s : ℕ) : Computes (longer (s:=s)) (20*(s+1)) 9 :=
  ((pick_widen (s+1) s).compute.tensor (pick_widen (s+1) s).compute).mono
    (by simp only [width_word]; omega) (by decide)

end HexagonV2.Arithmetic
