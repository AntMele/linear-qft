import LinearQFT.Classical.Streaming
import LinearQFT.Classical.Borrow

/-! Compute measured differences with a single borrow bit per row. -/

namespace LinearQFT.DecodeRAM
open Decoder RAM RAM.Expr RAM.Cmd

def measured (u : Bank) : Val := .load u (.reg .layer) (.reg .check)

def owed (v : Bank) : Val := measured v + .load .borrow 0 (.reg .check)

def difference (u v : Bank) : Val := .low (measured u + 2 - owed v)

def borrowBit (u v : Bank) : Val := .select (owed v - measured u) 1 0

def subtractWords (u v : Bank) : Code :=
  tab .borrow 0 .check .h 0 ▷
  loop .layer .p (tab .syndrome (.reg .layer) .check .h (difference u v) ▷
    tab .borrow 0 .check .h (borrowBit u v))

variable {m h p d D k : ℕ} {a : Mem} {l : Env} {x y : Fin h → Word p}
  {u v : Bank} {j : Fin h}

theorem measured_spec (hx : Words (a u) x) (hk : k < p)
    (hl : l .layer = k) (hj : l .check = j) :
    (measured u).eval (shape m h p d D) a l = digit (x j).val k := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  have hp : k ≤ limit m h p d D := by unfold limit; omega
  have hw : digit (x j).val k ≤ limit m h p d D := (digit_lt _ _).le.trans
    (by unfold limit; omega)
  simp only [measured,eval,cap_eq,hl,hj,min_eq_left hp,min_eq_left hh,hx k hk j,min_eq_left hw]

theorem owed_spec (hy : Words (a v) y) (hk : k < p)
    (hl : l .layer = k) (hj : l .check = j)
    (hc : a .borrow 0 j = loan (x j) (y j) k) :
    (owed v).eval (shape m h p d D) a l = digit (y j).val k + loan (x j) (y j) k := by
  have hh : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
  have hu := loan_lt (x j) (y j) k
  have hv := digit_lt (y j).val k
  rw [owed,eval_add,measured_spec hy hk hl hj]
  simp only [eval,cap_eq,hj,Nat.zero_min,min_eq_left hh,hc]
  unfold limit; omega

theorem difference_spec (hx : Words (a u) x) (hy : Words (a v) y) (hk : k < p)
    (hl : l .layer = k) (hj : l .check = j)
    (hc : a .borrow 0 j = loan (x j) (y j) k) :
    (difference u v).eval (shape m h p d D) a l = digit (x j - y j).val k := by
  have hp := digit_lt (x j).val k
  have hw : 2 ≤ limit m h p d D := by unfold limit; omega
  have hw' : digit (x j).val k + 2 ≤ limit m h p d D := by unfold limit; omega
  rw [difference,eval,eval_sub,eval_add,measured_spec hx hk hl hj,owed_spec hy hk hl hj hc]
  simp only [eval,cap_eq,min_eq_left hw,min_eq_left hw',diff_digit _ _ hk]

theorem borrowBit_spec (hx : Words (a u) x) (hy : Words (a v) y) (hk : k < p)
    (hl : l .layer = k) (hj : l .check = j)
    (hc : a .borrow 0 j = loan (x j) (y j) k) :
    (borrowBit u v).eval (shape m h p d D) a l = loan (x j) (y j) (k+1) := by
  have hw : 1 ≤ limit m h p d D := by unfold limit; omega
  rw [borrowBit,eval,eval_sub,measured_spec hx hk hl hj,owed_spec hy hk hl hj hc]
  simp only [eval,cap_eq,Nat.zero_min,min_eq_left hw,borrow_digit _ _ hk]



def Unchanged (a b : Mem) : Prop := ∀ j, j ≠ .borrow → j ≠ .syndrome → b j = a j

theorem Unchanged.tables {G : Graph m h} {b : Mem}
    (hu : Unchanged a b) (ht : Tables G a) : Tables G b := by
  constructor
  · rw [hu .col] <;> first | exact ht.col | decide
  · rw [hu .row] <;> first | exact ht.row | decide
  · rw [hu .rowLen] <;> first | exact ht.rowLen | decide
  · rw [hu .adjacent] <;> first | exact ht.adjacent | decide
  · rw [hu .adjLen] <;> first | exact ht.adjLen | decide

theorem subtract_spec (hx : Words (a u) x) (hy : Words (a v) y)
    (hu : u ≠ .borrow ∧ u ≠ .syndrome) (hv : v ≠ .borrow ∧ v ≠ .syndrome) (l : Env) :
    let b := (subtractWords u v).exec (shape m h p d D) l a
    Unchanged a b ∧ Words (b .syndrome) (x-y) := by
  let s := shape m h p d D
  let I := fun k b => Unchanged a b ∧
    (∀ i, i < k → ∀ j : Fin h, b .syndrome i j = digit (x j - y j).val i) ∧
    (∀ j : Fin h, b .borrow 0 j = loan (x j) (y j) k)
  suffices hh : I p ((subtractWords u v).exec s l a) from ⟨hh.1,hh.2.1⟩
  rw [subtractWords,exec]
  apply loop_spec I
  · refine ⟨fun _ h _ => tab_frame h, by simp, fun j => ?_⟩
    rw [tab_value eval_zero j.isLt,eval_zero,loan_zero]
  intro k b hkp hinv
  have hk : k < p := hkp
  let l' := Function.update l .layer k
  let c := exec s l' b (tab .syndrome (.reg .layer) .check .h (difference u v))
  let e := exec s l' c (tab .borrow 0 .check .h (borrowBit u v))
  have hbc (z : Bank) (hz : z ≠ .syndrome) : c z = b z := tab_frame hz
  have hce (z : Bank) (hz : z ≠ .borrow) : e z = c z := tab_frame hz
  have hl (j : Fin h) : Function.update l' .check j.val Var.layer = k := by simp [l']
  have hl' : (reg .layer : Val).eval s b l' = k := by
    rw [eval, show l' .layer = k from Function.update_self _ _ _]
    exact min_eq_left (show k ≤ limit m h p d D by unfold limit; omega)
  have hx' : Words (b u) x := by rw [hinv.1 u hu.1 hu.2]; exact hx
  have hy' : Words (b v) y := by rw [hinv.1 v hv.1 hv.2]; exact hy
  change I (k+1) e
  refine ⟨fun z hz hs => (hce _ hz).trans ((hbc _ hs).trans (hinv.1 _ hz hs)),?_,?_⟩
  · intro i hi j
    rw [hce _ (by decide)]
    unfold c
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he|hlt
    · subst i
      rw [tab_value hl' j.isLt]
      exact difference_spec hx' hy' hk (hl j) (Function.update_self _ _ _) (hinv.2.2 _)
    · rw [tab_row (show i ≠ (reg .layer : Val).eval s b l' by omega)]
      exact hinv.2.1 _ hlt _
  · intro j
    unfold e
    rw [tab_value eval_zero j.isLt]
    have hx'' : Words (c u) x := by rw [hbc _ hu.2]; exact hx'
    have hy'' : Words (c v) y := by rw [hbc _ hv.2]; exact hy'
    apply borrowBit_spec hx'' hy'' hk (hl j) (Function.update_self _ _ _)
    rw [hbc _ (by decide),hinv.2.2]

end LinearQFT.DecodeRAM
