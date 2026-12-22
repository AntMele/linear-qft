import UnitaryQFT.Panels.TestAll

/-! For the analysis only, attach the input and output windows to the same row. The two physical passes have precisely the same live slots, so their product tests each pair of bits at matching addresses. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Panels

open Probes BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff


variable {f : A → B} {x : Tray n p A} {y : Tray n p B}
def mapped (f : A → B) (v : Fields p A) : Fields p B := (v.1,f v.2)

theorem same_live (h : Match (mapped f) x y) (i : Fin n) (j : Fin (2^d)) :
    live (Aligned.line x i) j = live (Aligned.line y i) j := by
  rw [live,live,Aligned.line,Aligned.line]
  have hh := congrFun h.flags i
  cases hx : x.1 i
  · rw [←hh,hx]; rfl
  · rw [←hh,hx,←h.payload i hx]
    rfl

theorem same_controls (h : Match (mapped f) x y) (t : Tape n d (Label p)) (i : Fin n) :
    controls (x,t) i = controls (y,t) i :=
  Prod.ext (funext (same_live h i)) rfl

theorem same_amount (h : Match (mapped f) x y) (t : Tape n d (Label p)) :
    amount (x,t) = amount (y,t) := by
  unfold amount
  exact sum_congr rfl fun i _ => congrArg debit (same_controls h t i)

theorem unfold_test {f : A → Views w} {y : Tray n p (Views w)}
    (h : Match (mapped f) x y) (pre : Bool) (t : Tape n d (Label p)) :
    test pre (y,t) = Aligned.sample x
      (fun a z => (Window.localPart p).ask pre (streams (f a)) z) t := by
  refine prod_congr rfl fun i _ => ?_
  rw [←same_controls h t i]
  refine prod_congr rfl fun j _ => ?_
  by_cases hx : x.1 i
  · simp only [controls,view,←h.payload i hx,mapped]
  · simp [controls,live,Aligned.line,hx]

abbrev Both (w : ℕ) := Views w × Views w

def joint (w : ℕ) := (fieldCodec w).prod (fieldCodec w)
noncomputable def paired (p : ℕ) (u : Both w) :=
  (Window.localPart p).effect (streams u.1) (streams u.2)

theorem together {v : Tray n p (Both w)} {X Y : Tray n p (Views w)}
    (hx : Match (mapped Prod.fst) v X) (hy : Match (mapped Prod.snd) v Y)
    (t : Tape n d (Label p)) :
    test true (X,t) * test false (Y,t) / (2:ℂ)^amount (X,t) =
      Aligned.sample v (paired p) t := by
  rw [unfold_test hx,unfold_test hy,←same_amount hx]
  simp only [amount,debit,controls,Aligned.sample]
  rw [←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [←prod_pow_eq_pow_sum,←prod_mul_distrib,←prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  cases hv : live (Aligned.line v i) j <;> simp [Window.split,paired]

end Panels

end UnitaryQFT.Preprocessing.Wired
