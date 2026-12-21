import UnitaryQFT.Product.Modular

/-! Reject exactly the seeds outside the image of the residue packing.
The physical circuit also returns the all-zero address in that case. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding

variable {M p s r g : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
  {X : Type} [Reg X]

abbrev W (p : ℕ) (I : Type) := I → Word p
def enc (p : ℕ) (x : Grid M I) : W p I := fun i => encode p (x i)
def dec (M : ℕ) (x : W p I) : Grid M I := fun i => decode M (x i)

omit [Fintype I] [DecidableEq I] in
theorem dec_enc (hp : M+1 = 2^p) (x : Grid M I) :
    dec M (enc p x) = x := funext fun _ => decode_encode hp _

theorem seed_words (p : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    ∃ e : Word (p*Fintype.card I) ≃ W p I, Wiring e := by
  rw [show p*Fintype.card I = width (W p I) by simp [W,mul_comm]]
  obtain ⟨e,he,_⟩ := word_wiring (W p I)
  exact ⟨e,he⟩

def good (M : ℕ) (x : W p I) := decide (∀ i, x i ≠ (M : Word p))

omit [NeZero M] in
theorem good_cost (M p : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Computes (good M (I:=I) (p:=p)) (Fintype.card I*(56*p+56)) := by
  have hp (i : I) : Projection (fun x : W p I => x i) :=
    fun j => .inr ⟨(i,j),fun _ => rfl⟩
  have hc := Computes.every (f:=fun x : W p I => fun i =>
    !(decide (x i = (M : Word p)))) (fun i => ((test_cost _).pre (hp i)).negate)
  convert hc using 1
  · funext x
    simp [good]

omit [DecidableEq I] in
theorem residues_eq (hp : M+1 = 2^p) (e : Word r ≃ W p I) (x : Word r) :
    residues M e x = if good M (e x) then some (dec M (e x)) else none := by
  have hinj := pack_injective (M:=M) e (by omega)
  have he (w : Grid M I) : residues M e x = some w ↔ pack e w = x :=
    Function.partialInv_of_injective hinj _ _
  have hm : (M : Word p).val = M := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt];omega
  split
  next h =>
    simp only [good,decide_eq_true_eq] at h
    apply (he _).mpr
    apply e.injective
    rw [pack,Equiv.apply_symm_apply]
    funext i
    have hu : (e x i).val < M :=
      lt_of_le_of_ne (limit hp _) (fun hv => h i (by rw [← hv,ZMod.natCast_zmod_val]))
    simp only [dec,decode,ZMod.val_natCast,Nat.mod_eq_of_lt hu,ZMod.natCast_zmod_val]
  next h =>
    cases hh : residues M e x with
    | none => rfl
    | some w =>
      exfalso
      apply h
      rw [good,decide_eq_true_eq,← (he w).mp hh,pack,Equiv.apply_symm_apply]
      intro i hi
      have hv := congrArg ZMod.val hi
      rw [hm,ZMod.val_natCast,Nat.mod_eq_of_lt ((ZMod.val_lt (w i)).trans_le (by omega))] at hv
      exact (ZMod.val_lt _).ne hv

def mask (z : Word s × Bool) := (if z.2 then z.1 else 0, !z.2)

theorem mask_cost (s : ℕ) : Computes (mask (s:=s)) (51*s+5) := by
  let T := Word s × Bool
  have ha (i : Fin s) : Projection (fun x : T => bitsEquiv s x.1 i) :=
    fun _ => .inr ⟨Sum.inl i,fun _ => rfl⟩
  have hb : Projection (fun x : T => x.2) := Projection.snd
  have hc := Computes.assemble (f:=fun x : T => fun i => bitsEquiv s x.1 i && x.2)
    (fun i => (Computes.proj (ha i)).conjunction (Computes.proj hb))
  have hi : Projection (bitsEquiv s).symm := by
    intro i
    exact .inr ⟨(i,()),fun x => congrFun ((bitsEquiv s).apply_symm_apply x) i⟩
  convert (hc.map hi).pair (Computes.proj hb).negate using 1
  · funext x
    refine Prod.ext ?_ rfl
    apply (bitsEquiv s).injective
    simp only [mask,Equiv.apply_symm_apply]
    funext i
    cases x.2 <;> simp [bitsEquiv_apply,bit]
  · rw [Fintype.card_fin];omega

/-- The arithmetic on valid residues may be any reversibly computable
map. No convention for its output on an invalid seed is required. -/
theorem address_cost (hp : M+1 = 2^p) {e : Word r ≃ W p I} (hw : Wiring e)
    (a : X → Grid M I → Word s)
    (ha : Computes (fun z : X × W p I => a z.1 (dec M z.2)) g) :
    Computes (address (residues M e) a) (g+Fintype.card I*(56*p+56)+ (51*s+5)) := by
  have he : Projection e := fun i => .inr (hw i)
  have hc := (ha.pair ((good_cost M p I).pre Projection.snd)).seq (mask_cost s)
  convert hc.pre (projPair Projection.fst (he.comp Projection.snd)) using 1
  funext z
  simp only [address,mask,residues_eq hp,zeros_word]
  cases good M (e z.2) <;> rfl

end UnitaryQFT.Product.Cyclic.Modular
