import UnitaryQFT.Product.LabelRead
import UnitaryQFT.Decoder.SortLookup

/-! Block lookup with repetitions. Split each address into a block
number and an offset, route all the requests at once, then select
one bit from each returned block. The input is padded with zeros. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort

namespace Lookup

variable {s n a d : ℕ}

theorem lookup (A : Type) [Reg A] (hn : n ≤ 2^a) :
    Computes (fun x : Query (Fin n) A a => x.2 ∘ x.1)
      (10000*2^a*(a+1)^2*(a+1+width A)) := by
  let pad (x : Fin n → Word a) (i : Fin (2^a)) :=
    if h : i.val < n then x ⟨i.val,h⟩ else (0 : Word a)
  have hp : Projection pad := by
    rintro ⟨i,j⟩
    by_cases h : i.val < n
    · exact .inr ⟨(⟨i.val,h⟩,j),fun x => by simp [pad,h]⟩
    · exact .inl ⟨false,fun x => by simp [pad,h]⟩
  have hr : Projection (fun y : Fin (2^a) → A => y ∘ Fin.castLE hn) :=
    fun z => .inr ⟨(Fin.castLE hn z.1,z.2),fun _ => rfl⟩
  convert ((lookup_cost A (Fintype.card_fin (2^a))).pre
    (projPair (hp.comp Projection.fst) Projection.snd)).map hr using 1
  funext x i
  simp [pad]

def high (a d : ℕ) (x : Word s) : Word a := ↑(x.val / 2^d)

theorem high_proj (s a d : ℕ) : Projection (high (s:=s) a d) := by
  intro j
  change Fin a at j
  have he (x : Word s) : bit (high a d x) j.val = bit x (j.val+d) := by
    rw [high,bit_cast _ j.isLt,Nat.testBit_div_two_pow]
    rfl
  by_cases hj : j.val+d < s
  · exact .inr ⟨(⟨_,hj⟩:Fin s),fun x => he x⟩
  · exact .inl ⟨false,fun x => (he x).trans (bit_high _ (not_lt.mp hj))⟩

def block (d : ℕ) (x : Word s) (i : Word a) := high (2^d) (2^d*i.val) x

theorem block_proj (s a d : ℕ) : Projection (block (s:=s) (a:=a) d) :=
  fun i => high_proj s (2^d) (2^d*i.1.val) i.2

def low (d : ℕ) (x : Word s) : Word (logSize (2^d)) := ↑((x.val : Word d)).val

theorem low_proj (s d : ℕ) : Projection (low (s:=s) d) :=
  (Projection.widen d _).comp (Projection.widen s d)

theorem low_val (d : ℕ) (x : Word s) : (low d x).val = x.val % 2^d := by
  have hc : 2*2^d ≤ 2^logSize (2^d) := Nat.le_pow_clog (by decide : 1 < 2) _
  rw [low,ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (Nat.mod_lt _ (by positivity)).trans_le (by omega)

theorem read_block (h : logSize s = a+d) (x : Word s) (i : Word (logSize s)) :
    addressBit (block d x (high a d i),low d i) = bit x i.val := by
  have hi : i.val / 2^d < 2^a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← h]
    exact ZMod.val_lt i
  have hj : i.val % 2^d < 2^d := Nat.mod_lt _ (by positivity)
  change bit (high (2^d) (2^d*(high a d i).val) x) (low d i).val = _
  rw [low_val,high,high,ZMod.val_natCast,Nat.mod_eq_of_lt hi,bit_cast _ hj,
    Nat.testBit_div_two_pow,Nat.mod_add_div]
  rfl

theorem reads (h : logSize s = a+d) (hn : n ≤ 2^a) :
    Computes (fun z : Word s × (Fin n → Word (logSize s)) => fun i =>
      bit z.1 (z.2 i).val) (10000*2^a*(a+1)^2*(a+1+2^d) + n*(616*2^d)) := by
  let X := Word s × (Fin n → Word (logSize s))
  have hk : Projection (fun f : Fin n → Word (logSize s) => fun i => high a d (f i)) :=
    fun i => ((high_proj _ _ _).comp (get_proj i.1)) i.2
  have hl : Projection (fun z : X => fun i => low d (z.2 i)) :=
    fun i => ((low_proj _ _).comp ((get_proj i.1).comp Projection.snd)) i.2
  have hc := (lookup (Word (2^d)) hn).pre
    (projPair (hk.comp Projection.snd) ((block_proj s a d).comp Projection.fst))
  let Y := (Fin n → Word (2^d)) × (Fin n → Word (logSize (2^d)))
  let f (z : Y) (i : Fin n) := addressBit (z.1 i,z.2 i)
  have ht (i : Fin n) : Computes (fun z => f z i) (616*2^d) :=
    (addressBit_cost (s:=2^d) (show 0 < 2^d by positivity)).pre (projPair ((get_proj i).comp Projection.fst)
      ((get_proj i).comp Projection.snd))
  have hu := (hc.pair (Computes.proj hl)).seq (Computes.assemble (f:=f) ht)
  rw [width_word,add_zero,Fintype.card_fin] at hu
  convert hu using 1
  funext z i
  exact (read_block h _ _).symm

end Lookup

/-- The order of the requests is arbitrary. The same address may
occur any number of times. We spend O(s log² s) gates on sorting
and only O(s) more on local reads. -/
theorem readAt_lookup (hq : q = paperWidth s) (hs : 2 ≤ s) :
    Computes (readAt (s:=s) (q:=q)) (162464*s*(logSize s+1)^2) := by
  let d := Nat.log 2 (logSize s)
  let a := logSize s - d
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hl : 2 ≤ logSize s :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by norm_num; omega)
  have he : 2^logSize s ≤ 4*s := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds
      (show 1 ≤ s by omega)).2.1).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))
  have hd : 2^d ≤ logSize s := Nat.pow_log_le_self _ (by omega)
  have hda : logSize s < 2^d*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hm : logSize s = a+d := by
    have := (Nat.lt_two_pow_self (n:=d))
    dsimp [a]
    omega
  have hp : 2^a * 2^d = 2^logSize s := by rw [← pow_add,← hm]
  have hw : 2^d*2 ≤ q := by
    have hh := (paper_width_bounds (show 1 ≤ s by omega)).2.2.1
    rw [← hq] at hh
    have ht := Nat.pow_le_pow_right (by omega : 0 < logSize s) (by decide : 2 ≤ 4)
    nlinarith
  have hn : degree s q ≤ 2^a := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    exact (Nat.div_mul_le_self (4*s) q).trans (calc
      _ ≤ 2^a * (2^d*2) := by rw [← mul_assoc,hp]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hw)
  have ht : a+1+2^d ≤ 4*2^d := by omega
  have hb : (logSize s+1)^2 ≥ 1 := Nat.one_le_pow _ _ (by omega)
  apply (Lookup.reads hm hn).mono
  calc
    _ ≤ 10000*2^a*(logSize s+1)^2*(4*2^d) + 2^a*(616*2^d)*(logSize s+1)^2 := by
      apply Nat.add_le_add
      · gcongr; omega
      · exact (Nat.mul_le_mul_right _ hn).trans (Nat.le_mul_of_pos_right _ hb)
    _ = 40616*(2^a*2^d)*(logSize s+1)^2 := by ring
    _ ≤ 40616*(4*s)*(logSize s+1)^2 := by rw [hp];gcongr
    _ = _ := by ring

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
