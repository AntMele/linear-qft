import UnitaryQFT.Encoding.Compare
import UnitaryQFT.Encoding.Coherent
import UnitaryQFT.Phases.Pivots
import UnitaryQFT.Synthesis.Block

/-!
The comparison contribution to the signed average in Appendix J.
The random register always has M bits, including the unused high bits.
We allow the thermometer bits to be computed coherently from earlier
choices rather than supposing that the prefix length is fixed.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Shifts

variable {X : Type} [Fintype X] [DecidableEq X] {M d c : ℕ}

theorem count_three (M d : ℕ) (hd : 2 ≤ d) (hm : d ≤ M) :
    (univ.filter fun r : Word M => reject3 (thermometer M d) r = false).card =
      2^(M-d)*3 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm d b, Nat.add_sub_cancel]
  let e : Word d ≃ Fin (2^d) := Equiv.ofBijective
    (fun x => ⟨x.val,ZMod.val_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h),by simp⟩)
  let a := (joinEquiv b d).symm.trans ((Equiv.refl _).prodCongr e)
  have he (r : Word (b+d)) : (a r).2.val = r.val % 2^d := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (joinEquiv b d).surjective r
    simp only [a,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.symm_apply_apply]
    exact (join_low x y).symm
  let T := univ.filter (fun i : Fin (2^d) => i.val < 3)
  have ha : univ.filter (fun r : Word (b+d) => reject3 (thermometer (b+d) d) r = false) =
      (univ ×ˢ T).map a.symm.toEmbedding := by
    ext r
    rw [mem_map]
    simp only [mem_filter,mem_univ,true_and,reject3_thermometer,decide_eq_false_iff_not,
      not_le,mem_product,T,Equiv.toEmbedding_apply,Equiv.symm_apply_eq]
    rw [← he r]
    simp
  have ht : T.card = 3 := by
    simpa [T] using Batch.comparison_count (h := d) (w := 0) hd
  rw [ha,card_map,card_product,ht,card_univ,card_word]

def coin (u : LinearQFT.Bits M) : ℂ :=
  ((univ.filter fun r : Word M => reject3 u r = false).card : ℂ) / 2^M

theorem coin_value (M d : ℕ) (hd : 2 ≤ d) (hm : d ≤ M) :
    coin (thermometer M d) = 3 / (2:ℂ)^d := by
  rw [coin,count_three M d hd hm]
  push_cast
  rw [show (2:ℂ)^M = 2^(M-d)*2^d by rw [← pow_add,Nat.sub_add_cancel hm]]
  field_simp

theorem subtraction_coin {h w : ℕ} (hw : w + 2 ≤ h) (hm : h-w ≤ M) :
    (1/4:ℂ) * (1/2^w) * coin (thermometer M (h-w)) = 3/4 * (1/2^h) := by
  rw [coin_value M (h-w) (by omega) hm,
      show (2:ℂ)^h = 2^w * 2^(h-w) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

def compareAt (u : X → LinearQFT.Bits M) (r : Word M) :=
  move (fun z : X × Bool => (z.1,z.2 ^^ reject3 (u z.1) r))

def compareCoin (u : X → LinearQFT.Bits M) :=
  (onRight (X × Bool) (wordHadamards M))ᴴ *
    multiplex (compareAt u) * onRight (X × Bool) (wordHadamards M)

theorem coin_block (u : X → LinearQFT.Bits M) :
    zeroBlock (init (X × Bool) (0 : Word M) * init X false) (compareCoin u) =
      diagonal (fun x => coin (u x)) := by
  have he : zeroBlock (init (X × Bool) (0 : Word M) * init X false) (compareCoin u) =
      zeroBlock (appendWork (init X false) (plus M)) (multiplex (compareAt u)) := by
    rw [zeroBlock,compareCoin,zeroBlock,appendWork,← uniform_entry,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,coherent_average]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,read_block,compareAt,move,plus,norm_sc_sq,coin,
      eq_comm (a := false),← sum_filter,div_eq_mul_inv]
  · simp [Matrix.sum_apply,read_block,compareAt,move,h]

variable [Reg X]

theorem comparison_gates {u : X → LinearQFT.Bits M} (h : Computes u c) :
    Gates 3 (multiplex (compareAt u)) (141*M+144+c) (141*M+144+c) := by
  let F := fun _ : X => fun v : LinearQFT.Bits M => fun z : Word M × Bool =>
    (z.1,z.2 ^^ reject3 v z.1)
  have hu : Reversible 3 (useOn fun x => F x (u x)) (141*M+144+c) (141*M+144+c) := by
    apply h X id (Projection.self X) _ F (141*M+144)
    intro D _ _ _ p q _ hq
    have hh := compare_projected (hq.comp (Projection.fst (B := Word M))) Projection.snd 3
    exact (hh.view (Wiring.assoc _ _ _).symm).mono le_rfl (by omega)
  have hv := hu.view ((Wiring.swapLast _ _ _).trans (Wiring.assoc _ _ _))
  apply hv.gate.congr
  ext ⟨⟨x,b⟩,r⟩ ⟨⟨y,d⟩,s⟩
  change (if ((x,b),r) = ((y,d ^^ reject3 (u y) s),s) then (1:ℂ) else 0) = _
  by_cases ht : r = s <;> simp [multiplex,compareAt,move,ht]

theorem compareCoin_gates {u : X → LinearQFT.Bits M} (h : Computes u c) :
    Gates 3 (compareCoin u) (143*M+144+c) (141*M+144+c) := by
  have hh := (wordHadamards_gates M).right (X × Bool)
  exact ((hh.adjoint.mul (comparison_gates h)).mul hh).mono (by omega) (by omega)

theorem coin_compiles {u : X → LinearQFT.Bits M} (h : Computes u c) :
    Compiles (diagonal (fun x => coin (u x))) (143*M+144+c) := by
  apply Compiles.of_aux ((compareCoin_gates h).view (Wiring.assoc _ _ _).symm)
    (by rw [width_prod,width_bool,width_word]; omega) le_rfl (by omega)
  intro x y
  have he : zeroBlock (init X false)
      (zeroBlock (init (X × Bool) (0:Word M)) (compareCoin u)) =
      diagonal (fun x => coin (u x)) := by
    rw [← coin_block u]
    simp only [zeroBlock,conjTranspose_mul,Matrix.mul_assoc]
  rw [← he,read_block,read_block,zeros_prod,zeros_word,zeros_bool]
  rfl

end UnitaryQFT.Encoding
