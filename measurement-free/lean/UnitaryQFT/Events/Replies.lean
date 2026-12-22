import UnitaryQFT.Events.Bill

/-! Collect the order and digit flags in rank order, and multiply the responses from all occupied slots. Only the flags return to the original rows. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

variable {x : Boxes m s t} {y : Form m (s+t)} {v : Jobs n p s t} {a : Address m n}
variable (hk : s+t < p) (ha : Gather.Maps (send p x y) v a)
  (hv : Replicate.Copies (send p x y) v)

abbrev Bus (n s t : ℕ) := Fin n → Report (s+t)

def feedback (z : Rolls n p s t) : Bus n s t :=
  fun i => single (joinWord (z i).2.1 (z i).2.2) (z i).1.1

def folded (y : Form m (s+t)) (a : Address m n) (z : Rolls n p s t)
    (i : Fin m) (j : Fin 3) :=
  report (selectedPicks (fetch y a z) i j) (pointsOf (fetch y a z) i j)

theorem readStep (i : Fin m) (j : Fin 3) (z : Rolls n p s t) :
    (Drawing.reduce (s+t)).scan (feedback z ∘ a (addr i j)) (size (tickets (y i) j)) =
      folded y a z i j := by
  apply Gather.Reducer.congr
  intro l hl
  simp only [Function.comp_apply,liftPoint,liftFlag,dif_pos hl,feedback,
    selectedPicks,pointsOf,picksOf,fetch,Lottery.select]
  cases (z (a (addr i j) l)).1.1 <;> rfl

noncomputable section

def point (h b : ℕ) (u : Job s t) (z : Full p s t) :=
  let v := response h b u.1 (Lottery.select z.1) z.2
  if u.2 then conj v else v

def product (h b : ℕ) (v : Jobs n p s t) (z : Rolls n p s t) :=
  ∏ r, if v.1 r then point h b (v.2 r).2 (z r) else 1

def factors {p : ℕ} (h b d : ℕ) (x : Boxes m s t) (y : Form m (s+t)) (r : Replies m (s+t)) :=
  ∏ i, front (p:=p) h b d (x i) (y i) (fun j => r (addr i j))

include hk ha hv in
theorem product_eq (z : Rolls n p s t) :
    product h b v z =
      ∏ i, ∏ j, turn j (responsesAt h b (x i)
        (selectedPicks (fetch y a z) i j) (pointsOf (fetch y a z) i j)) := by
  rw [product,prod_rank hk ha hv (point h b)]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [responsesAt,turn_prod]
  simp only [point,job,decide_eq_true_eq,turn]
  rfl

include hk ha hv in
theorem returned (z : Rolls n p s t) (r : Replies m (s+t))
    (hr : ∀ i, r i = (Drawing.reduce (s+t)).scan (feedback z ∘ a i) (Replicate.amount (send p x y) i)) :
    factors (p:=p) h b d x y r * product h b v z =
      rows h b d x (selectedPicks (fetch y a z)) (pointsOf (fetch y a z)) := by
  rw [factors,product_eq hk ha hv,←prod_mul_distrib]
  simp only [hr,send_size hk,readStep,folded,rows,row]

end

end Events

end UnitaryQFT.Preprocessing.Wired
