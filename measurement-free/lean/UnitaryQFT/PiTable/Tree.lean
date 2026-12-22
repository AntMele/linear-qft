import UnitaryQFT.PiTable.Bounds

/-! At every internal node use five multiplications at the local precision. The recursive calls operate on disjoint halves of the interval. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

def merge (a : ℕ) (z r : Node) : Charged Node :=
  let m := multiply a
  let v := m z.num r.odd
  let x := m v.out r.scale
  let y := m r.num z.odd
  let u := m z.odd r.odd
  let w := m z.scale r.scale
  ⟨⟨x.out+y.out,u.out,w.out⟩,v.cost+x.cost+y.cost+u.cost+w.cost+4*scan (2^a)⟩

theorem merge_eq {z r : Node} (hb : 2 ≤ b) (h : Safe p b i d z)
    (ht : Safe p b (i+2^d) d r) :
    (merge (extent p (d+1)) z r).out = z.join r := by
  let m := multiply (extent p (d+1))
  have hi := cap_mono p (Nat.le_succ d)
  have he (x : ℕ) (hx : x ≤ capacity p d) (y : ℕ) (hy : y ≤ capacity p d) :
      (m x y).out = x*y := multiply_valid _ x (hx.trans hi) y (hy.trans hi)
  obtain ⟨hn,ho,hs⟩ := h.bounds hb
  obtain ⟨htn,hto,hts⟩ := ht.bounds hb
  have hw : z.num*r.odd ≤ capacity p (d+1) :=
    (Nat.mul_le_mul hn hto).trans_eq (next_capacity p d).symm
  have hv : (m (z.num*r.odd) r.scale).out = z.num*r.odd*r.scale :=
    multiply_valid _ _ hw _ (hts.trans hi)
  unfold merge
  simp only [show multiply (extent p (d+1)) = m from rfl,he _ hn _ hto,hv,he _ htn _ ho,
    he _ ho _ hto,he _ hs _ hts]
  rfl

def baseCost (p : ℕ) := 32*Exact.Fee.mul (2*p+16) + 32*Exact.Fee.plus (2*p+16)

def tree (p b : ℕ) : ℕ → ℕ → Charged Node
  | 0,i => ⟨Node.leaf b i,baseCost p⟩
  | d+1,i =>
    let z := tree p b d i
    let r := tree p b d (i+2^d)
    let t := merge (extent p (d+1)) z.out r.out
    ⟨t.out,z.cost+r.cost+t.cost⟩

theorem tree_spec (hb : 2 ≤ b) (hb' : b ≤ 3) (hi : i+2^d ≤ 2^p) :
    Safe p b i d (tree p b d i).out := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    exact ⟨Node.leaf_rep hb i,fits_leaf hb' (by omega)⟩
  | succ d ih =>
    rw [pow_succ,mul_two,← add_assoc] at hi
    have hl := ih (i:=i) ((Nat.le_add_right _ _).trans hi)
    have hr := ih (i:=i+2^d) hi
    rw [tree]
    dsimp only
    rw [merge_eq hb hl hr]
    exact hl.join hr

theorem root_spec (hb : 2 ≤ b) (hb' : b ≤ 3) (p : ℕ) :
    Safe p b 0 p (tree p b p 0).out := tree_spec hb hb' (by simp)

end UnitaryQFT.Preprocessing.PiTable
