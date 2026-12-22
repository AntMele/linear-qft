import HexagonV2.Physical.Tables
import HexagonV2.Physical.Selection

/-!
# Constant-depth three-to-two compression

The low bits and the carry bits are computed independently at each
position. We shift the carries by wiring and discard the high bit,
as all arithmetic is modulo a power of two.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

abbrev Saved (s : ℕ) := Word s × Word s
abbrev Triple (s : ℕ) := Saved s × Word s

def value (x : Saved s) : Word s := x.1 + x.2

def double (s : ℕ) (x : Word s) := x*2

def predecessor (j : Fin s) : Option (Fin s) :=
  if 1 ≤ j.val then some ⟨j.val-1,by omega⟩ else none

theorem pick_double (s : ℕ) : Pick (double s) := by
  apply Pick.of_bits predecessor
  · intro i j k
    unfold predecessor
    split <;> split <;> simp
    intro hi hj
    have := congrArg Fin.val (hi.trans hj.symm)
    apply Fin.ext
    dsimp at this
    omega
  · intro x j
    change bit (x * 2) j.val = ((predecessor j).map (fun i => bit x i.val)).getD false
    have hh : x * 2 = ((x.val * 2^1 : ℕ) : Word s) := by simp
    rw [hh,bit_cast _ j.isLt,Nat.testBit_mul_two_pow]
    unfold predecessor
    split <;> simp_all [bit]

def splitBit (x : Three) : Bool × Bool :=
  (lowSum x.1.1 x.1.2 x.2,carryBit x.1.1 x.1.2 x.2)

def tripleBits (s : ℕ) : Triple s ≃ (Fin s → Three) :=
  (((((bitsEquiv s).prodCongr (bitsEquiv s)).trans (splitRows _ _ _).symm).prodCongr
    (bitsEquiv s))).trans (splitRows _ _ _).symm

def joinBits (s : ℕ) : (Fin s → Bool × Bool) ≃ Saved s :=
  (splitRows _ _ _).trans ((bitsEquiv s).symm.prodCongr (bitsEquiv s).symm)

theorem triple_layout (s : ℕ) : Wiring (tripleBits s) := by
  rintro ⟨i,((u|u)|u)⟩
  · exact ⟨Sum.inl (Sum.inl i),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),fun _ => rfl⟩
  · exact ⟨Sum.inr i,fun _ => rfl⟩

theorem join_layout (s : ℕ) : Wiring (joinBits s) := by
  apply Wiring.symm (e:=(joinBits s).symm)
  rintro ⟨i,(u|u)⟩
  · exact ⟨Sum.inl i,fun _ => rfl⟩
  · exact ⟨Sum.inr i,fun _ => rfl⟩

def raw (x : Triple s) : Saved s := joinBits s (fun i => splitBit (tripleBits s x i))
def align (y : Saved s) : Saved s := (y.1,double s y.2)
def compress (x : Triple s) : Saved s := align (raw x)

theorem compress_cost :
    ∃ C : ℕ, ∀ s, Computes (compress (s:=s)) (s*C) C := by
  obtain ⟨g,hg⟩ := Local.of_fun splitBit
  refine ⟨g+19,fun s => ?_⟩
  have ha := ((hg.rows (Fin s)).input (triple_layout s)).output (join_layout s)
  have hb := (Computes.copy (Word s)).tensor (pick_double s).compute
  exact (ha.seq hb).mono (by simp [mul_add,mul_comm]; omega) (by omega)

def weight (s : ℕ) (i : Fin s) (b : Bool) : Word s :=
  if b then 2^i.val else 0

theorem weight_bits (x : Word s) : ∑ i : Fin s, weight s i (bit x i.val) = x :=
  word_expansion _

theorem weight_split (i : Fin s) (x : Three) :
    weight s i (splitBit x).1 + weight s i (splitBit x).2 * 2 =
      weight s i x.1.1 + weight s i x.1.2 + weight s i x.2 := by
  rcases x with ⟨⟨a,b⟩,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [weight,splitBit,lowSum,carryBit] <;> ring

theorem raw_bits (x : Triple s) (i : Fin s) :
    (bit (raw x).1 i,bit (raw x).2 i) = splitBit (tripleBits s x i) := by
  let v := fun i => splitBit (tripleBits s x i)
  exact congrFun ((joinBits s).symm_apply_apply v) i

theorem compress_value (x : Triple s) : value (compress x) = value x.1 + x.2 := by
  change (raw x).1 + (raw x).2 * 2 = x.1.1 + x.1.2 + x.2
  have h := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => weight_split i (tripleBits s x i))
  simp only [← raw_bits] at h
  change (∑ i : Fin s, (weight s i (bit (raw x).1 i) + weight s i (bit (raw x).2 i) * 2)) =
    ∑ i : Fin s, (weight s i (bit x.1.1 i) + weight s i (bit x.1.2 i) + weight s i (bit x.2 i)) at h
  simpa only [Finset.sum_add_distrib,← Finset.sum_mul,weight_bits] using h

end HexagonV2.Arithmetic
