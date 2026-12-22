import UnitaryQFT.Tiles.Mass

/-! The replication circuit emits one slot per requested factor. Their order is irrelevant since all the factors are scalar. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}


open Crossing Sampling Replicate
abbrev Orders (m p q : ℕ) := Replicate.Data m p (Point p q)

theorem to_product (s : Finset I) (f : I → Additive ℂ) :
    (∑ i ∈ s, f i).toMul = ∏ i ∈ s, (f i).toMul := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx,prod_insert hx,←ih]
    rfl

theorem replicated {x : Replicate.Data m p A} {y : Replicate.Data n p A} (h : Copies x y)
    (f : A → ℂ) :
    (∏ i, if y.1 i then f (y.2 i).2 else 1) = ∏ i, f (x.2 i).2 ^ Replicate.amount x i := by
  have he := congrArg Additive.toMul (h (fun z => Additive.ofMul (f z.2)))
  unfold Replicate.weight Replicate.ordered at he
  have hz : Additive.toMul (0:Additive ℂ) = 1 := rfl
  have hm (x : ℂ) : Additive.toMul (Additive.ofMul x) = x := rfl
  simp only [to_product,apply_ite Additive.toMul,hm,hz,
    prod_const,card_range] at he
  exact he

def height (p : ℕ) := Replicate.height 1 p
def rows (c : Compact.Machine) (p : ℕ) := c.size (2^height p)
def chunks (c : Compact.Machine) := 2048*(c.ratio*2)

theorem rows_bound (c : Compact.Machine) (hp : 16 ≤ p) :
    rows c p * Dyadic.wordWidth p ≤ chunks c * 2^p := by
  apply packedSlots hp
  refine (c.size_le (by positivity : 0 < 2^height p)).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa only [one_mul,height,Replicate.height] using Select.power_le (Select.slots_pos p)

def issued (c : Compact.Machine) (x : Orders m p q) : Orders (rows c p) p q :=
  produce c (pointCodec p q) p (height p) x

def labels (x : Orders m p q) : ListMark m p q := fun i => (x.1 i,(x.2 i).2)
noncomputable def tails (c : Compact.Machine) (x : Orders m p q) :=
  target true (labels (issued c x))

theorem tails_eq (c : Compact.Machine) (x : Orders m p q) (h : total x ≤ Select.slots p) :
    tails c x = ∏ i, rate (x.2 i).2 ^ Replicate.amount x i := by
  exact replicated (y:=issued c x) (x:=x) (Replicate.generated (pointCodec p q) c (J:=1) x (by simpa using h)) rate

def labelRead (m p q : ℕ) := fun i : Fin m =>
  let z := Routing.Wires.root (Orders m p q)
  (z.fst.idx i).pair (z.snd.idx i).snd

def emitCost (c : Compact.Machine) :=
  Replicate.bound c 1 2050 + 300*chunks c

def emit (c : Compact.Machine) (hp : 16 ≤ p) :
    Code (fun z : Orders (Select.slots p) p (Dyadic.wordWidth p) => labels (issued c z))
      (emitCost c*2^p) := by
  let w := Dyadic.wordWidth p
  let l := pointCodec p w
  have hw : w ≤ 1024*p := by have := (Dyadic.word_range p).2;unfold w;omega
  let a := Replicate.generate l c (p:=p) (m:=Select.slots p) (J:=1) (D₀:=2050)
    (by omega) (by decide) (by simp) (by omega)
  let v := Routing.Wires.array (labelRead (rows c p) p w)
  let o := Replicate.pinOrder l (rows c p) p
  refine (a.thenDo o (v.read (markPins (rows c p) p w))).weaken ?_
  have h := rows_bound c hp
  have hj := Outer.word_bound p
  have he := Nat.mul_le_mul_left (rows c p) hj
  unfold emitCost
  dsimp only [w]
  ring_nf at he h ⊢
  omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
