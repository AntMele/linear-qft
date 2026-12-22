import HexagonV2.Lookup.Feed
import HexagonV2.Lookup.Judge

/-!
# Selecting a single bit

At each internal node the low address is copied to both children,
which operate on disjoint halves in parallel. The high address bit
chooses their result. The total number of address bits copied across
the tree is linear in the table size.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- A direct binary selector, defined also on padded inputs. -/
def chooseBit (z : Word d × (Fin n → Bool)) :=
  if h : z.1.val < n then z.2 ⟨z.1.val,h⟩ else false

def highBit (z : Word 1 × Bool × Bool) : Bool :=
  if z.1.val = 0 then z.2.1 else z.2.2

theorem choose_pair (hn : n = 2^k) (x : Word 1) (y : Word k)
    (z : Fin (n+n) → Bool) :
    chooseBit (joinWord x y,z) =
      highBit (x,chooseBit (y,z ∘ L),chooseBit (y,z ∘ R)) := by
  have hx : x.val < 2 := ZMod.val_lt x
  have hy : y.val < n := hn ▸ ZMod.val_lt y
  have hz : (joinWord x y).val < n+n := by
    have hh := ZMod.val_lt (joinWord x y)
    exact hh.trans_eq (by rw [hn,add_comm 1 k,pow_succ,mul_two])
  simp only [chooseBit,dif_pos hz,dif_pos hy,highBit,Function.comp_apply]
  split
  · apply congrArg z
    apply Fin.ext
    simp [L,‹x.val=0›]
  · have hh : x.val = 1 := by omega
    apply congrArg z
    apply Fin.ext
    simp [R,hh,hn]

theorem choose_step (hn : n = 2^k) (h : Computes (chooseBit (d:=k) (n:=n)) g d)
    (ha : Computes highBit a a) :
    Computes (chooseBit (d:=1+k) (n:=n+n)) (18*k+2*g+9+a) (18+d+9+a) := by
  have hp := (Computes.copy (Word k)).fork (Computes.copy (Word k))
  have hs := feed hp ((h.tensor h).input (Wiring.zip _ _ _ _))
  have hw := ((Wiring.join 1 k).symm.prod (cut_layout Bool n)).trans (Wiring.assoc _ _ _)
  have he := (((Computes.copy (Word 1)).tensor hs).input hw).seq ha
  apply (he.mono ?_ ?_).change
  · rintro ⟨w,z⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := (joinEquiv 1 k).surjective w
    change highBit (((joinEquiv 1 k).symm (joinEquiv 1 k (x,y))).1,
      chooseBit (((joinEquiv 1 k).symm (joinEquiv 1 k (x,y))).2,z ∘ L),
      chooseBit (((joinEquiv 1 k).symm (joinEquiv 1 k (x,y))).2,z ∘ R)) = _
    rw [Equiv.symm_apply_apply]
    exact (choose_pair hn x y z).symm
  · simp only [width_word]; omega
  · omega

def selectorCost (a k : ℕ) := (a+100)*2^k - (18*k+a+27)

theorem selector_step (a k : ℕ) :
    18*k+2*selectorCost a k+9+a ≤ selectorCost a (k+1) := by
  have ht : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have hu := Nat.mul_le_mul_left a ht
  unfold selectorCost
  rw [pow_succ]
  ring_nf at hu ⊢
  omega


theorem selector_tree (ha : Computes highBit a a) (k : ℕ) (hn : n = 2^k) :
    Computes (chooseBit (d:=k) (n:=n)) (selectorCost a k) ((a+30)*(k+1)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    have hh := ((row_pick Bool (0 : Fin 1)).compute).onSecond (Word 0)
    apply (hh.mono (by simp [selectorCost]) (by omega)).change
    intro z
    have hz : z.1.val < 1 := ZMod.val_lt _
    simp only [chooseBit,dif_pos hz]
    exact congrArg z.2 (Subsingleton.elim _ _)
  | succ k ih =>
    rw [pow_succ 2 k,mul_two] at hn
    subst n
    have hh := choose_step (n:=2^k) rfl (ih rfl) ha
    rw [add_comm 1 k] at hh
    exact hh.mono (selector_step a k) (by ring_nf; omega)

def readDigit (z : Word d × Word (2^d)) : Bool := bit z.2 z.1.val

theorem readDigit_cost :
    ∃ c : ℕ, ∀ d : ℕ, Computes (readDigit (d:=d)) (c*2^d) (c*(d+1)) := by
  obtain ⟨a,ha⟩ := Local.of_fun highBit
  refine ⟨a+100,fun d => ?_⟩
  have he := (selector_tree ha d rfl).input ((Wiring.refl (Word d)).prod (bits_layout (Word (2^d))))
  apply (he.mono (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (by omega))).change
  intro z
  change chooseBit (z.1,Reg.enc z.2) = _
  rw [chooseBit,dif_pos (ZMod.val_lt z.1)]
  rfl

end HexagonV2.Lookup
