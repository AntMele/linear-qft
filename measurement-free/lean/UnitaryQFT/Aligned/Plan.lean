import UnitaryQFT.Aligned.Average
import UnitaryQFT.Aligned.Flags

/-! The input windows have width O(2^l), and there are 2^u groups with u+l=p. Even after copying, the total number of window bits is linear in 2^p. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


variable {u : ℕ}

structure SizePlan (p u l d : ℕ) : Prop where
  positive : 2 ≤ p
  split : u+l=p
  width : p ≤ 2^l
  depth : 1 ≤ d
  slots : Select.slots p ≤ 4*2^u * 2^d

def rows (c : Machine) (u : ℕ) := c.size (2^(u+3))

theorem rows_le (c : Machine) (u : ℕ) : rows c u ≤ c.ratio*8*2^u := by
  apply (c.size_le (show 0 < 2^(u+3) by positivity)).trans
  rw [pow_add]; exact le_of_eq (by ring)

def charge (c : Machine) := 90000+Replicate.scale c*8*19

theorem linear (c : Machine) (h : SizePlan p u l d) (ha : a ≤ 10*2^l) :
    (2^u+2^u*(p+(p+a))) + 5000*2^u*(p+a+1) +
      Replicate.cost c p (p+a) (u+3) (2^u) ≤ charge c * 2^p := by
  have hh : 2^u ≤ (c.ratio+1)*2^(u+3) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ u+3)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hz : 2^u * 2^l = 2^p := by rw [←pow_add,h.split]
  have hw := h.width
  have hu := h.split
  unfold charge
  rw [add_mul]
  apply Nat.add_le_add
  · rw [←hz]
    have h₁ := Nat.mul_le_mul_left (2^u) hw
    have h₂ := Nat.mul_le_mul_left (2^u) ha
    have h₃ := Nat.le_mul_of_pos_right (2^u) (by positivity : 0 < 2^l)
    ring_nf at h₁ h₂ h₃ ⊢
    omega
  · apply (Replicate.cost_le c _ _ _ hh).trans
    apply (Nat.mul_le_mul_left _ (by
      have := h.positive
      omega : u+3+p+(p+a)+1 ≤ 19*2^l)).trans
    rw [←hz,pow_add]
    exact le_of_eq (by ring)

theorem valid (h : SizePlan p u l d) {x : BatchRows (2^u) p A}
    (ht : Multiplicity.degree x.1 ≤ Select.slots p) : total (groups d x) ≤ 2^(u+3) := by
  exact (total_le h.positive h.depth (ht.trans h.slots)).trans (by rw [pow_add];omega)

variable [Reg A] [Fintype A] [DecidableEq A] (c : Machine) (t : Codec A a)

def issue (u d : ℕ) (x : BatchRows (2^u) p A) : Tray (rows c u) p A :=
  Replicate.produce c ((Codec.plain p).prod t) p (u+3) (groups d x)

abbrev Views (w : ℕ) := Word w × Word w × Word w

def fieldCodec (w : ℕ) := (Codec.plain w).prod ((Codec.plain w).prod (Codec.plain w))

def generate (h : SizePlan p u l d) (ha : w+(w+w) ≤ 10*2^l) :
    Code (issue (p:=p) c (fieldCodec w) u d) (charge c*2^p) :=
  ((groupCode (fieldCodec w) _ p d).thenDo (pinOrder ((Codec.plain p).prod (fieldCodec w)) _ p)
    (produceCode ((Codec.plain p).prod (fieldCodec w)) c p (u+3) (2^u))).weaken (linear c h ha)

omit [Fintype A] [DecidableEq A] in
theorem issued (h : SizePlan p u l d) {z : BatchRows (2^u) p A}
    (ht : Multiplicity.degree z.1 ≤ Select.slots p) :
    Copies (groups d z) (issue c t u d z) :=
  Replicate.correct c _ _ _ (valid h ht)

omit [Fintype A] [DecidableEq A] in
theorem same [Reg B] (s : Codec B b) (h : SizePlan p u l d) {z : BatchRows (2^u) p A}
    (ht : Multiplicity.degree z.1 ≤ Select.slots p) (f : A → B) :
    Match (fun v => (v.1,f v.2)) (issue c t u d z) (issue c s u d (z.1,f ∘ z.2)) :=
  compatible c ((Codec.plain p).prod t) ((Codec.plain p).prod s)
    ⟨rfl,fun _ _ => rfl⟩ (valid h ht)

end Aligned

end UnitaryQFT.Preprocessing.Wired
