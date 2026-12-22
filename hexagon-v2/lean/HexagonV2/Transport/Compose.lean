import HexagonV2.Transport.Labels

/-!
# Following a row through two label arrays

Only marked rows are selected. Thus a second valid selection preserves
the first one and the payload at every marked row.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def Blank (x : Marks m) (y : Fin m → A) := ∀ i, x i = false → y i = zeros A

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem rows_blank (sel : Fin m → Option I) (y : I → A) :
    Blank (rows sel y).1 (rows sel y).2 := by
  intro i hi
  cases h : sel i <;> simp [h,rows] at hi ⊢

theorem Packed.source {x : Marks m} {sel : Fin n → Option (Fin m)} (h : Packed x sel)
    {j : Fin n} {i : Fin m} (hj : sel j = some i) : x i = true := by
  let f := fun t => if t=i then 1 else (0:ℕ)
  have he := single_le_sum (s:=univ) (f:=fun t => ((sel t).map f).getD 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [h f,sum_eq_single_of_mem i (mem_univ i)] at he
  · cases e : x i
    · simp [hj,e,f] at he
    · rfl
  · intro j _ hj
    simp [f,hj]

def follow (r : Fin n → Option I) (q : Fin l → Option (Fin n)) : Fin l → Option I :=
  fun i => (q i).bind r

theorem Packed.follow {x : Marks m} {r : Fin n → Option (Fin m)} {q : Fin l → Option (Fin n)}
    (hr : Packed x r) (hq : Packed (fun i => (r i).isSome) q) :
    Packed x (Transport.follow r q) := by
  intro T _ f
  let g := fun i => ((r i).map f).getD 0
  trans ∑ j, ((q j).map g).getD 0
  · refine sum_congr rfl fun j _ => ?_
    cases e : q j <;> simp [Transport.follow,e,g]
  rw [hq g,←hr f]
  refine sum_congr rfl fun i _ => ?_
  cases e : r i <;> simp [e,g]

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem rows_follow {r : Fin n → Option I} {q : Fin l → Option (Fin n)}
    (hq : Packed (fun i => (r i).isSome) q) (y : I → A) :
    rows q (rows r y).2 = rows (follow r q) y := by
  apply Prod.ext
  · funext j
    cases e : q j with
    | none => simp [rows,follow,e]
    | some i => simp [rows,follow,e,hq.source e]
  · funext j
    cases e : q j <;> simp [rows,follow,e]

end HexagonV2.Transport
