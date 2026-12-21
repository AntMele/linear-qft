import UnitaryQFT.Encoding.CompareCounts
import UnitaryQFT.Encoding.GroupBitsWeight

/-! Karatsuba multiplication. The additions in the middle product
require an extra bit. With input width 2^d+2, each recursive call
therefore fits in width 2^(d-1)+2. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Encoding

namespace Karatsuba
variable {s n h p k : ℕ}

abbrev Pair (n : ℕ) := Word n × Word n

def wide (x : Pair n) : Word (n+n) := (x.1.val:Word (n+n)) * x.2.val

theorem wide_val (x : Pair n) : (wide x).val = x.1.val*x.2.val := by
  rw [wide,← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (ZMod.val_lt x.1) (ZMod.val_lt x.2)

private theorem constant_if (c : Word n) : Projection (fun b : Bool => if b then c else 0) := by
  intro i
  cases h : atBit c i
  · refine .inl ⟨false,?_⟩
    rintro (_|_)
    · simp
    · exact h
  · refine .inr ⟨(),?_⟩
    rintro (_|_)
    · simp
    · exact h

private theorem finiteSum {X I : Type} [Reg X] [Fintype I] [DecidableEq I]
    (f : X → I → Word n) (hf : ∀ i, Computes (fun x => f x i) k) :
    Computes (fun x => ∑ i, f x i) (Fintype.card I*(k+addBudget n)) := by
  have aux (S : Finset I) : Computes (fun x => ∑ i ∈ S, f x i) (S.card*(k+addBudget n)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Computes.proj (Projection.const (A:=X) (0:Word n))
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,Nat.succ_mul,show S.card*(k+addBudget n)+(k+addBudget n) =
        k+S.card*(k+addBudget n)+addBudget n by omega]
      simpa only [sum_insert hi] using (hf i).plusWords ih
  simpa using aux univ

private theorem base (n : ℕ) :
    Computes (wide (n:=n)) (n*(n*(51+addBudget (n+n))+addBudget (n+n))) := by
  let f (z : Pair n) (i j : Fin n) : Word (n+n) :=
    if bit z.1 i && bit z.2 j then 2^i.val * 2^j.val else 0
  have hc (i j : Fin n) : Computes (fun z => f z i j) 51 := by
    have hl : Projection (fun z : Pair n => bit z.1 i) :=
      fun _ => .inr ⟨Sum.inl i,fun _ => rfl⟩
    have hr : Projection (fun z : Pair n => bit z.2 j) :=
      fun _ => .inr ⟨Sum.inr j,fun _ => rfl⟩
    exact ((Computes.proj hl).conjunction (Computes.proj hr)).map (constant_if _)
  have he := finiteSum (fun z i => ∑ j, f z i j)
    (fun i => finiteSum (fun z j => f z i j) (hc i))
  rw [Fintype.card_fin] at he
  convert he using 1
  funext z
  rw [wide,← binary_word z.1,← binary_word z.2,Nat.cast_sum,Nat.cast_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,digit_if,bit]
  split <;> split <;> simp_all only [Bool.and_true,Bool.and_false,reduceCtorEq,if_true,
    if_false,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,
    mul_one,mul_zero,zero_mul]

def extend (x : Word h) : Word (h+1) := x.val

theorem extend_val (x : Word h) : (extend x).val = x.val := by
  rw [extend,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

def total (x : Pair h) := extend x.1 + extend x.2

theorem total_val (x : Pair h) : (total x).val = x.1.val + x.2.val := by
  rw [total,extend,extend,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt]
  rw [pow_succ]
  have h₁ := ZMod.val_lt x.1
  have h₂ := ZMod.val_lt x.2
  omega

theorem total_cost (h : ℕ) : Computes (total (h:=h)) (addBudget (h+1)) :=
  sum_words ((Projection.widen _ _).comp Projection.fst)
    ((Projection.widen _ _).comp Projection.snd)

def shift (b : ℕ) (x : Word n) := (2:Word n)^b * x

theorem shift_proj (h : p ≤ n) : Projection (shift (n:=n) p) := by
  simpa only [shift,scaled,Nat.sub_sub_self h,ZMod.natCast_zmod_val] using
    Projection.scaledWord n n (n-p)


abbrev Triple (n : ℕ) := Word n × Word n × Word n

/-- After computing the three products, we access each of them by
projection. The high and low products are reused in the middle term. -/
def combine (h : ℕ) (z : Triple p) : Word p :=
  z.1 + shift h (z.2.1 - z.1 - z.2.2) + shift (h+h) z.2.2

theorem combine_cost (hh : h+h ≤ p) :
    Computes (combine (p:=p) h) (2*(93*p+2)+2*addBudget p) := by
  let L : Triple p → Word p := Prod.fst
  let M : Triple p → Word p := fun z => z.2.1
  let H : Triple p → Word p := fun z => z.2.2
  have hl : Projection L := Projection.fst
  have hm : Projection M := Projection.fst.comp Projection.snd
  have hr : Projection H := Projection.snd.comp Projection.snd
  have hc := (difference_compute p).pre (projPair hm hl)
  have he := (hc.pair (Computes.proj hr)).seq (difference_compute p)
  have ha := (Computes.proj hl).plusWords (he.map (shift_proj (show h ≤ p by omega)))
  exact (ha.plusWords (Computes.proj ((shift_proj hh).comp hr))).mono (by omega)

abbrev Halves (h : ℕ) := Pair h × Pair h

def low (x : Halves h) : Pair (h+1) := (extend x.1.2,extend x.2.2)
def mid (x : Halves h) : Pair (h+1) := (total x.1,total x.2)
def high (x : Halves h) : Pair (h+1) := (extend x.1.1,extend x.2.1)

def product (v : Pair (h+1)) : Word (h+h+(h+h)) := (wide v).val
def stage (x : Halves h) := (product (low x),product (mid x),product (high x))

theorem stage_cost (hc : Computes (wide (n:=h+1)) k) :
    Computes (stage (h:=h)) (3*k+2*addBudget (h+1)) := by
  have hl : Projection (low (h:=h)) := projPair
    ((Projection.widen h (h+1)).comp (Projection.snd.comp Projection.fst))
    ((Projection.widen h (h+1)).comp (Projection.snd.comp Projection.snd))
  have hr : Projection (high (h:=h)) := projPair
    ((Projection.widen h (h+1)).comp (Projection.fst.comp Projection.fst))
    ((Projection.widen h (h+1)).comp (Projection.fst.comp Projection.snd))
  have hm : Computes (mid (h:=h)) (addBudget (h+1) + addBudget (h+1)) :=
    ((total_cost h).pre Projection.fst).pair ((total_cost h).pre Projection.snd)
  have hv : Computes (product (h:=h)) k := hc.map (Projection.widen _ _)
  exact ((hv.pre hl).pair ((hm.seq hv).pair (hv.pre hr))).mono (by omega)

def unpack (x : Pair (h+h)) : Halves h :=
  ((joinEquiv h h).symm x.1,(joinEquiv h h).symm x.2)

theorem unpack_proj (h : ℕ) : Projection (unpack (h:=h)) := by
  have hu : Projection (joinEquiv h h).symm := fun i =>
    .inr ((Wiring.join h h).symm i)
  exact projPair (hu.comp Projection.fst) (hu.comp Projection.snd)

theorem formula (x : Pair (h+h)) :
    combine h (stage (unpack x)) = wide x := by
  obtain ⟨x,y⟩ := x
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinEquiv h h).surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := (joinEquiv h h).surjective y
  simp only [combine,stage,product,wide_val,low,mid,high,unpack,
    Equiv.symm_apply_apply,extend_val,total_val,shift]
  simp only [wide,join_apply,join_val]
  push_cast
  rw [pow_add (2:Word (h+h+(h+h))) h h]
  ring

theorem step (hc : Computes (wide (n:=h+1)) k) :
    Computes (wide (n:=h+h)) (3*k+2600*h+400) := by
  have hh := ((stage_cost hc).pre (unpack_proj h)).seq
    (combine_cost (show h+h ≤ h+h+(h+h) by omega))
  simp only [formula] at hh
  exact hh.mono (by unfold addBudget; omega)



theorem recursive (d : ℕ) :
    Computes (wide (n:=2^d+2)) (20000*3^d - 6000*2^d) := by
  induction d with
  | zero => exact (base 3).mono (by unfold addBudget; decide)
  | succ d ih =>
    have h₀ : (2:ℕ)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
    have h₁ := Nat.two_pow_pos d
    have hh : 2^(d+1)+2 = (2^d+1)+(2^d+1) := by rw [pow_succ]; omega
    rw [hh]
    exact (step (h:=2^d+1) ih).mono (by rw [pow_succ,pow_succ]; omega)

theorem padded {s n k : ℕ} (hs : s ≤ n) (hc : Computes (wide (n:=n)) k) :
    Computes (fun z : Pair s => z.1*z.2) k := by
  have he (x : Word s) : (x.val : Word n).val = x.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    exact (ZMod.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) hs)
  have hp := projPair ((Projection.widen s n).comp (Projection.fst (B:=Word s)))
    ((Projection.widen s n).comp Projection.snd)
  convert (hc.pre hp).map (Projection.widen (n+n) s) using 1
  funext z
  rw [wide_val,he,he,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end Karatsuba

/-- Clean reversible multiplication modulo 2^s. The same constant
bounds the auxiliary qubits and gates, including uncomputation. -/
theorem karatsuba : ∃ C : ℕ, ∀ {s d : ℕ}, s ≤ 2^d →
    Computes (fun x : Word s × Word s => x.1*x.2) (C*3^d) := by
  refine ⟨20000,?_⟩
  intro s d hs
  exact (Karatsuba.padded (hs.trans (Nat.le_add_right _ _)) (Karatsuba.recursive d)).mono
    (Nat.sub_le _ _)

end UnitaryQFT.Arithmetic
