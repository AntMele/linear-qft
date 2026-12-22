import HexagonV2.Transport.Fields

/-!
# Correct payloads on the return movement

For a valid label the prepared record contains exactly its rank and
its source payload. Every row that is free to choose its ports carries
zeros. Together these statements identify the complete output.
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

variable {x : Counts m p} {v : Labels m n p} {y : Fin m → A}

omit [Fintype A] [DecidableEq A] in
theorem cat_blank {z : Marks m} {t : Marks n} {u : Fin m → A} {w : Fin n → A}
    (hu : Blank z u) (hw : Blank t w) : Blank (cat z t) (cat u w) := by
  intro i
  unfold cat
  cases finSumFinEquiv.symm i with
  | inl i => exact hu i
  | inr i => exact hw i

omit [Fintype A] [DecidableEq A] in
theorem back_blank (v : Labels m n p) (h : Blank (live x) y) :
    Blank (billable x (present v)) (backRows (ranked v y,x,y)) := by
  have hc (b : Bool) : Blank (present v) (fun i => child b ((ranked v y).1 i,(ranked v y).2 i)) := by
    intro i hi
    have hh := rows_blank v (fun z => (z.1,y z.2)) i hi
    exact (congrArg (child b) (show ((ranked v y).1 i,(ranked v y).2 i) = zeros (Full p A)
      from Prod.ext hi hh)).trans (child_zero b)
  refine cat_blank ?_ (cat_blank (hc false) (hc true))
  intro i hi
  have ht := h i hi
  have he : x i = 0 := by
    apply (ZMod.val_eq_zero _).mp
    have hh : ¬ 1 ≤ (x i).val := of_decide_eq_false hi
    omega
  exact (congrArg spare (show (x i,y i) = zeros (Word p × A) by simp [he,ht])).trans spare_zero

def Matches (v : Labels m n p) (y : Fin m → A) (u : Fin n → Full p A) :=
  ∀ i r j, v i = some (r,j) → u i = (true,r,y j)

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem cat_matches {z : Labels m l p} {u : Fin n → Full p A} {w : Fin l → Full p A}
    (hu : Matches v y u) (hw : Matches z y w) : Matches (cat v z) y (cat u w) := by
  intro i
  unfold cat
  cases finSumFinEquiv.symm i with
  | inl i => exact hu i
  | inr i => exact hw i

omit [Fintype A] [DecidableEq A] in
theorem back_matches (x : Counts m p) (v : Labels m n p) (y : Fin m → A) :
    Matches (merge x v) y (backRows (ranked v y,x,y)) := by
  have hc (b : Bool) : Matches (double b v) y
      (fun i => child b ((ranked v y).1 i,(ranked v y).2 i)) := by
    intro i r j hi
    cases e : v i with
    | none => simp [double,e] at hi
    | some z =>
      simp only [double,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hi
      simp [ranked,rows,e,child,raiseRank,← hi.1,← hi.2]
  refine cat_matches ?_ (cat_matches (hc false) (hc true))
  intro i r j hi
  cases e : odd x i with
  | false => simp [saved,e] at hi
  | true =>
    simp [saved,e] at hi
    exact Prod.ext e (Prod.ext hi.1 (congrArg y hi.2))

omit [Fintype A] [DecidableEq A] in
theorem Matches.delivery {u : Fin n → Full p A} (h : Matches v y u)
    (G : Board n l k d b) :
    splitRows (Fin l) Bool (Word p × A) (rows (G.link (present v)) u).2 =
      ranked (follow v (G.link (present v))) y := by
  apply Prod.ext <;> funext j <;> cases e : G.link (present v) j with
  | none => simp [splitRows,ranked,rows,follow,e]
  | some i =>
    have hh := G.source_of_link _ e
    cases t : v i with
    | none => simp [present,t] at hh
    | some z => simp [splitRows,ranked,rows,follow,e,t,h i z.1 z.2 t]

end HexagonV2.Transport
