import UnitaryQFT.Encoding.CompareBlock

/-!
A coherent binary-to-thermometer conversion, with linear total cost.
At each doubling, the first half of the new thermometer string takes
the OR with the new high bit and the second half takes the AND.
The intermediate levels are kept until the comparison is complete.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset

variable {X : Type} [Reg X] {n k M : ℕ}

def extendBits (x : Bits n × Bool) : Bits (2*n) := fun i =>
  if h : i.val < n then x.1 ⟨i.val,h⟩ || x.2 else x.1 ⟨i.val-n,by omega⟩ && x.2

private def lower (x : Bits n × Bool) : Bits (2*n) := fun i =>
  if h : i.val < n then x.1 ⟨i.val,h⟩ else x.1 ⟨i.val-n,by omega⟩

private theorem lower_proj : Projection (lower (n := n)) := by
  rintro ⟨i,j⟩
  by_cases h : i.val < n
  · exact .inr ⟨.inl (⟨i.val,h⟩,j),fun x => by simp [lower,h]⟩
  · exact .inr ⟨.inl (⟨i.val-n,by omega⟩,j),fun x => by simp [lower,h]⟩

theorem extend_cost [Fintype X] [DecidableEq X] {p : X → Bits n × Bool} (hp : Projection p) :
    Reversible 3 (fun z : X × Bits (2*n) => (z.1,xorSubset univ z.2 (extendBits (p z.1))))
      (27*(2*n)) 2 := by
  let v (x : X) := lower (p x)
  let f (x : X) : Bits (2*n) := fun i => v x i && (p x).2
  let S := (univ : Finset (Pos (Bits (2*n)))).filter fun i => i.1.val < n
  have ha := lower_proj.comp hp
  have hb : Projection (fun x : X => fun _ : Fin (2*n) => (p x).2) := by
    rintro ⟨_,j⟩
    exact hp (.inr j)
  have hc : Reversible 3 (fun z : X × Bits (2*n) =>
      (z.1,xorSubset univ z.2 (f z.1))) ((2*n)*25) 2 := by
    have hw : (univ : Finset (Pos (Bits (2*n)))).card = 2*n := by
      rw [card_univ, ← width,width_array,width_bool,Fintype.card_fin,mul_one]
    rw [← congrArg (· * 25) hw]
    refine and_subset (f := f) univ ?_
    rintro ⟨i,j⟩
    exact ⟨fun x => v x i,fun x => (p x).2,fun _ => ha (i,j),fun _ => hb (i,j),fun _ => rfl⟩
  have hd := (hc.seq (copy_subset ha S)).seq (copy_subset hb S)
  have hs : S.card ≤ 2*n := by
    refine (card_le_univ _).trans ?_
    rw [← width,width_array,width_bool,Fintype.card_fin,mul_one]
  refine (hd.mono (by omega) (by decide)).change ?_
  rintro ⟨x,y⟩
  refine Prod.ext rfl (bit_ext ?_)
  rintro ⟨i,j⟩
  by_cases h : i.val < n
  · simp [f,S,v,lower,extendBits,h]
    cases y i <;> cases (p x).1 ⟨i.val,h⟩ <;> cases (p x).2 <;> rfl
  · simp [f,S,v,lower,extendBits,h]

theorem extend_computes (n : ℕ) :
    Computes (extendBits (n := n)) (55*(2*n)+2) := by
  intro X _ _ _ p hp T _ _ _ F k h
  have hc := extend_cost hp
  have hmid := h (X × Bits (2*n)) Prod.fst Prod.snd Projection.fst Projection.snd
  have hfull := ((((hc.left T).seq hmid).seq (hc.left T)).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := useOn (fun x => F x (extendBits (p x)))) hfull ?_).mono ?_ ?_
  · rintro ⟨x,t⟩
    let y := extendBits (p x)
    let a := xorSubset univ (zeros (Bits (2*n))) y
    change ((x,F x a t),xorSubset univ a y) = _
    simp only [a,y,xorSubset_zero,xorSubset_again,useOn]
  · rw [width_array,width_bool,Fintype.card_fin]; omega
  · rw [width_array,width_bool,Fintype.card_fin]; omega

def binaryLength (k : ℕ) (x : Word k) := thermometer (2^k) x.val

theorem binary_step (x : Word (k+1)) :
    thermometer (2*2^k) x.val =
      extendBits (binaryLength k (x.val : Word k),bit x k) := by
  have h : x.val < (2:ℕ)^(k+1) := ZMod.val_lt x
  conv_rhs at h => rw [pow_succ]
  funext i
  by_cases hx : x.val < 2^k
  · by_cases hi : i.val < 2^k <;>
      simp only [extendBits,binaryLength,thermometer,bit,Nat.testBit_lt_two_pow hx,
        ZMod.val_natCast,Nat.mod_eq_of_lt hx,hi,dite_true,dite_false] <;> simp
    omega
  · have hh : x.val - 2^k < 2^k := by omega
    have he : x.val = 2^k + (x.val-2^k) := by omega
    have hb : bit x k = true := by
      rw [bit,he,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hh]; rfl
    have hm : x.val % 2^k = x.val - 2^k := by
      conv_lhs => rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt hh]
    by_cases hi : i.val < 2^k <;>
      simp only [extendBits,binaryLength,thermometer,hb,ZMod.val_natCast,hm,hi,dite_true,dite_false] <;>
      simp <;> omega


theorem binary_compute (k : ℕ) :
    Computes (binaryLength k) (112*2^k) := by
  induction k with
  | zero =>
    apply Computes.mono _ (Nat.zero_le _)
    apply Computes.proj
    rintro ⟨i,j⟩
    refine .inl ⟨false,fun x => ?_⟩
    have h : x.val < 1 := ZMod.val_lt x
    simp [binaryLength,thermometer,show x.val = 0 by omega]
  | succ k ih =>
    have hhi : Projection (fun x : Word (k+1) => bit x k) :=
      fun _ => .inr ⟨⟨k,by omega⟩,fun _ => rfl⟩
    have h := ((ih.pre (Projection.widen (k+1) k)).pair
      (Computes.proj hhi)).seq (extend_computes (2^k))
    let C (n : ℕ) := Computes (fun x : Word (k+1) => thermometer n x.val) (112*n)
    change C (2^(k+1))
    rw [pow_succ']
    unfold C
    rw [show (fun x : Word (k+1) => thermometer (2*2^k) x.val) =
      fun x => extendBits (binaryLength k (x.val : Word k),bit x k) from funext binary_step]
    apply h.mono
    have hx : 0 < (2:ℕ)^k := by positivity
    omega

theorem unary_compute (M k : ℕ) :
    Computes (fun x : Word k => thermometer M x.val) (112*2^k) := by
  let truncate (a : Bits (2^k)) : Bits M :=
    fun i => if h : i.val < 2^k then a ⟨i.val,h⟩ else false
  have ht : Projection truncate := by
    rintro ⟨i,j⟩
    by_cases hi : i.val < 2^k
    · exact .inr ⟨(⟨_,hi⟩,j),fun x => by simp [truncate,hi]⟩
    · exact .inl ⟨false,fun x => by simp [truncate,hi]⟩
  have he (x : Word k) : thermometer M x.val = truncate (binaryLength k x) := by
    funext i
    have h := ZMod.val_lt x
    by_cases hi : i.val < 2^k
    · simp [truncate,binaryLength,thermometer,hi]
    · simp [truncate,thermometer,hi,show ¬i.val < x.val by omega]
  rw [funext he]
  exact (binary_compute k).map ht

end UnitaryQFT.Encoding
