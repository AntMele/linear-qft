import UnitaryQFT.Product.Residues
import UnitaryQFT.Product.Fanout
import UnitaryQFT.Encoding.CompareCounts
import UnitaryQFT.Encoding.GroupBitsWeight

/-! Arithmetic modulo M = 2^p - 1. Words keep the usual binary
representation, with the all-ones string reserved for rejection in a
random seed. All operations have a total circuit on every bit string. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding

variable {M p s r g : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def encode (p : ℕ) (x : ZMod M) : Word p := ↑x.val
def decode (M : ℕ) (x : Word p) : ZMod M := ↑x.val

omit [NeZero M] in
theorem limit (hp : M+1 = 2^p) (x : Word p) : x.val ≤ M := by
  have := ZMod.val_lt x
  omega

theorem encode_val (hp : M+1 = 2^p) (x : ZMod M) :
    (encode p x).val = x.val := by
  rw [encode,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ZMod.val_lt _).trans_le (by omega)

theorem decode_encode (hp : M+1 = 2^p) (x : ZMod M) :
    decode M (encode p x) = x := by rw [decode,encode_val hp,ZMod.natCast_zmod_val]

theorem test_cost (a : Word p) :
    Computes (fun x : Word p => decide (x = a)) (56*p) := by
  have hb (i : Fin p) : Computes (fun x : Word p =>
      decide (bitsEquiv p x i = bitsEquiv p a i)) 5 := by
    have hc : Projection (fun x : Word p => bitsEquiv p x i) :=
      fun _ => .inr ⟨i,fun _ => rfl⟩
    cases bitsEquiv p a i
    · simpa using (Computes.proj hc).negate
    · simpa using (Computes.proj hc).mono (by decide : 0 ≤ 5)
  have he := Computes.every (f:=fun x : Word p => fun i =>
    decide (bitsEquiv p x i = bitsEquiv p a i)) hb
  convert he using 1
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← funext_iff,Equiv.apply_eq_iff_eq]
  · rw [Fintype.card_fin];omega

private theorem fixed_control (c : Word p) :
    Projection (fun b : Bool => if b then c else 0) := by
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

omit [NeZero M] in
theorem normalize_cost (hp : M+1 = 2^p) :
    Computes (fun x : Word p => encode p (decode M x)) (237*p+4) := by
  have hc := (Computes.proj (Projection.self (Word p))).plusWords
    ((test_cost (M:Word p)).map (fixed_control 1))
  convert hc using 1
  · funext x
    have ha := limit hp x
    by_cases h : x.val = M
    · have he : x = (M : Word p) := by rw [← h,ZMod.natCast_zmod_val]
      rw [encode,decode,h,ZMod.natCast_self,ZMod.val_zero,Nat.cast_zero]
      simp only [he,decide_eq_true_eq,ite_true]
      rw [← Nat.cast_add_one,hp,ZMod.natCast_self]
    · have he : x ≠ (M : Word p) := by
        intro hx
        rw [hx,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : M < 2^p)] at h
        exact h rfl
      simp only [encode,decode,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : x.val < M),
        ZMod.natCast_zmod_val,decide_eq_true_eq,he,ite_false,add_zero]
  · unfold addBudget;omega

def sumWide (z : Word p × Word p) : Word (1+p) := ↑z.1.val + ↑z.2.val

def fold (x : Word (1+p)) : Word p :=
  let v := (joinEquiv 1 p).symm x
  v.2 + ↑v.1.val

omit [NeZero M] in
theorem fold_decode (hp : M+1 = 2^p) (z : Word p × Word p) :
    decode M (fold (sumWide z)) = decode M z.1 + decode M z.2 := by
  have hv : (sumWide z).val = z.1.val+z.2.val := by
    rw [sumWide,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [pow_add,pow_one]
    have := limit hp z.1
    have := limit hp z.2
    omega
  obtain ⟨⟨a,b⟩,he⟩ := (joinEquiv 1 p).surjective (sumWide z)
  rw [← he,join_apply,join_val] at hv
  have ha := ZMod.val_lt a
  change a.val < 2^1 at ha
  have hb := limit hp b
  have hc := limit hp z.1
  have hd := limit hp z.2
  have hu : b.val+a.val < 2^p := by
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h <;> simp [h] at hv <;> omega
  rw [fold,← he,Equiv.symm_apply_apply]
  simp only [decode]
  rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a.val < 2^p),
    Nat.mod_eq_of_lt hu,← Nat.cast_add,← hv]
  have hcast : ((2^p:ℕ) : ZMod M) = 1 := by rw [← hp]; simp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,hcast]
  ring

omit [NeZero M] in
theorem add_cost (hp : M+1 = 2^p) :
    Computes (fun z : Word p × Word p =>
      encode p (decode M z.1 + decode M z.2)) (599*p+193) := by
  have h₀ : Computes (sumWide (p:=p)) (addBudget (1+p)) :=
    sum_words ((Projection.widen p _).comp Projection.fst)
      ((Projection.widen p _).comp Projection.snd)
  have hw : Projection (joinEquiv 1 p).symm :=
    fun i => .inr ((Wiring.join _ _).symm i)
  have h₁ : Computes (fold (p:=p)) (addBudget p) :=
    sum_words (Projection.snd.comp hw)
      ((Projection.widen 1 p).comp (Projection.fst.comp hw))
  have hc := (h₀.seq h₁).seq (normalize_cost hp)
  simp only [fold_decode hp] at hc
  exact hc.mono (by unfold addBudget;omega)

omit [NeZero M] in
theorem neg_cost (hp : M+1 = 2^p) :
    Computes (fun x : Word p => encode p (-decode M x)) (330*p+6) := by
  have hpj := projPair (Projection.const (A:=Word p) (M:Word p)) (Projection.self _)
  have hc := ((difference_compute p).pre hpj).seq (normalize_cost hp)
  convert hc.mono (by omega : _ ≤ 330*p+6) using 1
  funext x
  have hM : (M : Word p).val = M := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt]; omega
  rw [decode,decode,ZMod.val_sub (by rw [hM];exact limit hp x),hM,Nat.cast_sub (limit hp x),
    ZMod.natCast_self,zero_sub]

theorem sub_cost (hp : M+1 = 2^p) :
    Computes (fun z : Word p × Word p =>
      encode p (decode M z.1 - decode M z.2)) (929*p+199) := by
  have hc := ((Computes.proj (Projection.fst (A:=Word p) (B:=Word p))).pair
    ((neg_cost hp).pre Projection.snd)).seq (add_cost hp)
  simp only [decode_encode hp] at hc
  rw [show (fun z : Word p × Word p => encode p (decode M z.1 - decode M z.2)) =
    fun z : Word p × Word p => encode p (decode M z.1 + -decode M z.2) by
      simp only [sub_eq_add_neg]]
  exact hc.mono (by omega)

/-- A rotation is implemented by swapping the two parts of the word. -/
def rotate (a b : ℕ) (x : Word (a+b)) : Word (a+b) :=
  ↑(joinEquiv b a ((joinEquiv a b).symm x).swap).val

theorem rotate_proj (a b : ℕ) : Projection (rotate a b) := by
  have hl : Projection (joinEquiv a b).symm := fun i => .inr ((Wiring.join _ _).symm i)
  have hr : Projection (joinEquiv b a) := fun i => .inr (Wiring.join _ _ i)
  exact (Projection.widen (b+a) (a+b)).comp
    (hr.comp (projPair (Projection.snd.comp hl) (Projection.fst.comp hl)))

omit [NeZero M] in
theorem rotate_value (a b : ℕ) (hp : M+1 = 2^(a+b)) (x : Word (a+b)) :
    decode M (rotate a b x) = 2^a * decode M x := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (joinEquiv a b).surjective x
  have hv := ZMod.val_lt (joinEquiv b a (v,u))
  conv_rhs at hv => rw [Nat.add_comm b a]
  have hcast : ((2 : ZMod M)^a)*2^b = 1 := by
    rw [← pow_add,← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← hp];simp
  simp only [rotate,decode,Equiv.symm_apply_apply,Prod.swap,ZMod.val_natCast,
    Nat.mod_eq_of_lt hv]
  simp only [join_apply,join_val]
  push_cast
  linear_combination -(u.val:ZMod M)*hcast

omit [NeZero M] in
theorem shifted (j : ℕ) (hj : j ≤ p) (hp : M+1 = 2^p) :
    ∃ f : Word p → Word p, Projection f ∧ ∀ x, decode M (f x) = 2^j * decode M x := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj
  subst p
  exact ⟨rotate j b,rotate_proj j b,rotate_value j b hp⟩

omit [NeZero M] in
theorem rotation_cost [NeZero p] (hp : M+1 = 2^p) (j : ZMod p) :
    Computes (fun x : Word p => encode p (rot j (decode M x))) (237*p+4) := by
  obtain ⟨f,hf,he⟩ := shifted _ (ZMod.val_lt j).le hp
  have hc := (normalize_cost hp).pre hf
  simp only [he] at hc
  exact hc

end UnitaryQFT.Product.Cyclic.Modular
