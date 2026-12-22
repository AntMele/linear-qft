import UnitaryQFT.Printer.PrintTower

/-! All encoder indices come from the input order by padding, grouping and adding a fixed number of tags. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}

theorem orderFinBool (S : Frame) : Order S (fun _ => finTwoEquiv) := by
  constructor
  · constructor
    intro T r l j hj
    apply FastNat.bool
    have H : ∀ i : Fin 2, (finTwoEquiv i).toNat = i.val := by decide
    simp only [H]
    exact hj.val
  · constructor
    intro T r l j hj
    apply Fast.byValue
    have H : ∀ i : Bool, (finTwoEquiv.symm i).val = i.toNat := by decide
    simp only [H]
    exact hj.bool

theorem indexBool (S : Frame) : Indexing S (fun _ => Index.mk 2 finTwoEquiv) :=
  ⟨.const S 2,orderFinBool S⟩

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Indexing.groups (e : Indexing S u) :
    Indexing S (fun i => groupIndex (u i)) :=
  (Indexing.fin (FastNat.const S 3)).prod ((indexBool S).prod e)

theorem FastNat.rowIndex (R : Encoder.Reader) (fn : FastNat S n) :
    Indexing S (fun i => rowsOf R (n i)) :=
  (Indexing.fin (fn.span R)).groups

theorem HasPorts.first (q : HasPorts S R) (fs : FastNat S s)
    (e : Indexing S u) (hn : ∀ i, 0 < (u i).count) :
    Flows S dir s (fun i => totalCap R * (u i).count)
      (fun i => Encoder.first R (u i)) := by
  have P : Map S (fun i => (spread R (u i).count).toFun) :=
    ⟨fun _ _ hj => (Fast.constant _ (0 : Fin 3)).pair
      ((Fast.fixed _ false).pair (Fast.byValue hj.val))⟩
  have V := Indexing.fin ((e.count.add e.count).output R)
  apply ((q.encoder fs (e.sum e) (fun i => Nat.add_pos_left (hn i) _)).link
    (Flows.inject (w:=fun i => spread R (u i).count) fs V P) V fs).mono
  intro i
  have h := hn i
  have L := output_le R (show 0 < (u i).count+(u i).count by omega)
  rw [totalCap,mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left (layerCap R*(u i).count) (Nat.succ_pos (Encoder.cap R)))
  · simp only [Index.fin,Index.sum,layerCap]
    ring_nf at L ⊢
    omega

theorem HasPorts.second (q : HasPorts S R) (fs : FastNat S s)
    (fn : FastNat S n) (hn : ∀ i, 0 < n i) :
    Flows S dir s (fun i => totalCap R * n i)
      (fun i => Encoder.second R (n i)) := by
  have H (i : S) := rowCount R (hn i)
  apply (q.encoder fs (fn.rowIndex R) (fun i => Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) (hn i)) (H i).1)).mono
  intro i
  rw [totalCap,mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) (H i).2

end UnitaryQFT.Preprocessing.Wired.Printer
