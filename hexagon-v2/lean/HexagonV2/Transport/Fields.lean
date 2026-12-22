import HexagonV2.Transport.Shifts
import HexagonV2.Transport.Return

/-!
# Preparing the rows for the return movement

Append the second child bit only on occupied rows. Hence an empty row
remains identically zero, even in the list for odd ranks.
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

open Replicate (pairs twice)
abbrev Full (p : ℕ) (A : Type) := Bool × Word p × A

def spare (z : Word p × A) : Full p A :=
  (bit z.1 0,twice (pairs z.1) false,z.2)

def child (b : Bool) (z : Full p A) : Full p A :=
  (z.1,raiseRank b (z.1,z.2.1),z.2.2)

theorem spare_cost (p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (spare (p:=p) (A:=A)) (60*(p+width A+1)) 45 := by
  have hb := (low_pick p).compute
  have hh := hb.fork ((hb.fork (pairs_pick p).compute).seq (raise_cost p false))
  have hs := (hh.tensor (Computes.copy A)).output (Wiring.assoc Bool (Word p) A)
  exact hs.mono (by rw [width_bool,width_word]; omega) (by omega)

theorem child_cost (p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] (b : Bool) :
    Computes (child (p:=p) (A:=A) b) (40*(p+width A+1)) 27 := by
  have h := (Pick.fst Bool (Word p)).compute.fork (raise_cost p b)
  have he := (h.tensor (Computes.copy A)).input (Wiring.assoc Bool (Word p) A).symm
  have hs := he.output (Wiring.assoc Bool (Word p) A)
  exact hs.mono (by rw [width_bool]; omega) (by omega)

omit [Fintype A] [DecidableEq A] in
theorem child_zero (b : Bool) : child b (zeros (Full p A)) = zeros (Full p A) := by
  simp [child,Full,raiseRank,twice]

omit [Fintype A] [DecidableEq A] in
theorem spare_zero : spare (zeros (Word p × A)) = zeros (Full p A) := by
  simp [spare,Full,pairs,twice]

abbrev Incoming (m n p : ℕ) (A : Type) := Replicate.Data n p A × Source m p A

def backRows (z : Incoming m n p A) : Fin (m+(n+n)) → Full p A :=
  cat (fun i => spare (z.2.1 i,z.2.2 i))
    (cat (fun j => child false (z.1.1 j,z.1.2 j))
      (fun j => child true (z.1.1 j,z.1.2 j)))

def heads (z : Incoming m n p A) : Counts m p × Marks n := (z.2.1,z.1.1)

def checklist (z : Counts m p × Marks n) :=
  (billable z.1 z.2,moving z.1 z.2)

theorem back_cost (m n p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (backRows (m:=m) (n:=n) (p:=p) (A:=A)) (90*(m+n)*(p+width A+1)) 54 := by
  have hh := ((spare_cost p A).rows (Fin m)).input (split_layout _ _ _).symm
  have hk (b : Bool) := ((child_cost p A b).rows (Fin n)).input (split_layout _ _ _).symm
  have hp := ((hk false).fork (hk true)).output (cat_layout n n _)
  have he := ((hh.tensor hp).input (Wiring.comm (Replicate.Data n p A)
    (Source m p A))).output (cat_layout _ _ _)
  simp only [Fintype.card_fin] at he
  exact he.mono (by ring_nf; omega) (by omega)

theorem heads_cost (m n p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (heads (m:=m) (n:=n) (p:=p) (A:=A)) (10*(m*p+n)) 9 := by
  have hx := (Pick.fst (Counts m p) (Fin m → A)).compute
  have hy := (Pick.fst (Marks n) (Fin n → Word p × A)).compute
  have ht := (hx.tensor hy).input (Wiring.comm (Replicate.Data n p A) (Source m p A))
  simp only [Marks,Counts,width_array,width_word,width_bool,Fintype.card_fin] at ht
  exact ht.mono (by ring_nf; omega) (by omega)

theorem checklist_cost (ht : Threshold c) (m n p : ℕ) :
    Computes (checklist (m:=m) (n:=n) (p:=p))
      ((c+50)*(m+n)*(p+1)) ((c+50)*(Nat.clog 2 p+1)) := by
  have hp := ((Computes.copy (Marks n)).fork (Computes.copy (Marks n))).output
    (cat_layout n n _)
  have hh := (((ht p 1).rows (Fin m)).tensor hp).output (cat_layout m _ _)
  have hk := ((((low_pick p).compute).rows (Fin m)).tensor hp).output (cat_layout m _ _)
  have he := hh.fork hk
  simp only [Marks,width_array,width_bool,Fintype.card_fin,fans] at he
  exact he.mono (by ring_nf; omega) (by ring_nf; omega)

end HexagonV2.Transport
