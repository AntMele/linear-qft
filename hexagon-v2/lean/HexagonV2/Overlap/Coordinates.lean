import HexagonV2.Overlap.Digits

/-!
# Reversibility of the overlapping transforms

Both maps are permutations of the full basis, even for offsets outside
the interval used in the preparation. Output words are read in reverse
order. We retain the high words, so they determine a single translation
of the number formed by all the low words.
-/

noncomputable section
namespace HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset
open scoped ComplexConjugate

variable {M g : ℕ} [NeZero M]

abbrev Source (M g : ℕ) := ZMod (M^(g+1)) × Words M g
abbrev Middle (M g : ℕ) := Words (M^2) g × ZMod M

def encode (a : Source M g) : Middle M g :=
  (fun i => pair (digit a.1 i.succ) (a.2 i) + ↑(digit a.1 i.castSucc).val,
    digit a.1 0)

theorem encode_injective : Function.Injective (encode (g := g) (M := M)) := by
  rintro ⟨x,d⟩ ⟨y,e⟩ h
  have step (i : Fin g) (h₀ : digit x i.castSucc = digit y i.castSucc) :
      digit x i.succ = digit y i.succ ∧ d i = e i := by
    have hu : pair (digit x i.succ) (d i) + ↑(digit x i.castSucc).val =
        pair (digit y i.succ) (e i) + ↑(digit y i.castSucc).val :=
      congrFun (congrArg Prod.fst h) i
    rw [h₀] at hu
    exact pair_inj (add_right_cancel hu)
  have he (i : Fin (g+1)) : digit x i = digit y i :=
    Fin.induction (congrArg Prod.snd h) (fun j hj => (step j hj).1) i
  exact Prod.ext ((digits M _).injective (funext he)) (funext fun i => (step i (he _)).2)

theorem size : Fintype.card (Source M g) = Fintype.card (Middle M g) := by
  simp only [Source,Middle,Words,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [← pow_mul,← pow_add,← pow_succ]
  congr 1; omega

def input (M g : ℕ) [NeZero M] : Source M g ≃ Middle M g :=
  Equiv.ofBijective encode ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨encode_injective,size⟩)

def reverseValue (w : Words M g) := ∑ i, (w i).val * M^(g-1-i.val)

omit [NeZero M] in
theorem reverse_step (w : Words M (g+1)) :
    reverseValue w = (w 0).val * M^g + reverseValue (fun i : Fin g => w i.succ) := by
  rw [reverseValue,Fin.sum_univ_succ,reverseValue]
  simp only [Nat.add_sub_cancel,Fin.val_zero,Nat.sub_zero,Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show g-(i.val+1)=g-1-i.val by omega]

theorem reverse_lt (w : Words M g) : reverseValue w < M^g := by
  induction g with
  | zero => simp [reverseValue]
  | succ g ih =>
    rw [reverse_step,pow_succ']
    calc
      _ < ((w 0).val+1)*M^g := by rw [add_mul,one_mul]; gcongr; exact ih _
      _ ≤ M*M^g := Nat.mul_le_mul_right _ (ZMod.val_lt _)

theorem reverse_inj : Function.Injective (reverseValue (M:=M) (g:=g)) := by
  induction g with
  | zero => exact fun _ _ _ => funext (fun i => Fin.elim0 i)
  | succ g ih =>
    intro x y he
    rw [reverse_step,reverse_step] at he
    have ht (w : Words M (g+1)) :
        ((w 0).val*M^g+reverseValue (fun i : Fin g => w i.succ))%M^g =
          reverseValue (fun i : Fin g => w i.succ) := by
      rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (reverse_lt _)]
    have hh := congrArg (· % M^g) he
    dsimp only at hh
    rw [ht x,ht y] at hh
    have hx := ih hh
    rw [hh] at he
    have h₀ : x 0 = y 0 := ZMod.val_injective M
      (Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos M) g) (Nat.add_right_cancel he))
    exact funext (Fin.cases h₀ (fun i => congrFun hx i))

def low (z : Middle M g) : Words M (g+1) :=
  Fin.cons z.2 (fun i => ((join M).symm (z.1 i)).2)

def high (z : Middle M g) : Words M g :=
  fun i => ((join M).symm (z.1 i)).1

def carry (k : Words M g) : ℤ :=
  ∑ i, signed (k i) * (M:ℤ)^(g-i.val)

def decode (z : Middle M g) : Source M g :=
  (↑(reverseValue (low z)) + ↑(carry (high z)),high z)

theorem decode_injective : Function.Injective (decode (g := g) (M := M)) := by
  intro z t he
  have hk : high z = high t := congrArg Prod.snd he
  have hu : (reverseValue (low z) : ZMod (M^(g+1))) + ↑(carry (high z)) =
      ↑(reverseValue (low t)) + ↑(carry (high t)) := congrArg Prod.fst he
  rw [hk] at hu
  have hv := congrArg ZMod.val (add_right_cancel hu)
  rw [ZMod.val_cast_of_lt (reverse_lt _),ZMod.val_cast_of_lt (reverse_lt _)] at hv
  have hw := reverse_inj hv
  refine Prod.ext (funext fun i => (join M).symm.injective (Prod.ext (congrFun hk i) ?_)) ?_
  · simpa [low] using congrFun hw i.succ
  · simpa [low] using congrFun hw 0

def output (M g : ℕ) [NeZero M] : Middle M g ≃ Source M g :=
  Equiv.ofBijective decode ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨decode_injective,size.symm⟩)

end HexagonV2.Overlap
