import UnitaryQFT.Printer.TowerCost
import UnitaryQFT.Printer.SecondGraph

/-! At one encoder level the input, the preceding level and the compressor outputs occupy consecutive registers. The same count applies in both directions. -/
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

theorem Flows.next (fs : FastNat S s) (fn : FastNat S n) (fm : FastNat S m)
    (fj : FastNat S j) (hn : ∀ i, n i = 4*m i) (hj : ∀ i, j i ≤ 2*m i)
    (h : ∀ i, j i ≤ n i)
    {a : ∀ i, Net (Fin (m i)) (Fin (j i))} {b : ∀ i, Net (Fin (n i)) (Fin (m i))}
    (ha : Flows S dir s (fun i => 4096*m i) a) (hb : Flows S dir s (fun i => 1024*n i) b) :
    Flows S dir s (fun i => 4096*n i) (fun i => stepNet (h i) (a i) (b i)) := by
  have v := Indexing.fin fn
  have w := Indexing.fin fm
  have e := Indexing.fin fj
  have q := v.sum (e.sum w)
  have f : Map S (fun i => (Encoder.embed (h i)).toFun) :=
    ⟨fun _ _ hj => Fast.byValue hj.val⟩
  have last := (Flows.inject (w:=fun i => Encoder.embed (h i)) fs e f).link hb v fs
  have post := (Flows.same fs e).split last e e w fs
  have sub := (hb.link ha w fs).link post e fs
  have full := (Flows.same fs v).split sub v v (e.sum w) fs
  have tail := Flows.inject (dir:=dir)
    (w:=fun i => (level (n i) (j i) (m i)).name.symm.toEmbedding) fs q q.order.back
  apply (full.link tail q fs).mono
  intro i
  have := hn i
  have := hj i
  simp only [Index.sum,Index.fin]
  omega

theorem HasPorts.next (q : HasPorts S R) (fs : FastNat S s)
    (fk : FastNat S k) (tk : Tiny S k)
    (v : Flows S dir s (fun i => 4096*Encoder.width R (k i)) (fun i => tower R (k i))) :
    Flows S dir s (fun i => 4096*Encoder.width R (k i+1)) (fun i => tower R (k i+1)) := by
  simp only [tower]
  exact Flows.next fs (fk.succ.width R tk.inc) (fk.width R tk) (fk.extent R tk)
    (fun _ => width_step ..) (fun _ => extent_le ..) (fun _ => room ..) v (q.compressor fs fk tk)

theorem Flows.initial (R : Encoder.Reader) (fs : FastNat S s) :
    Flows S dir s (fun _ => 4096*Encoder.width R 0) (fun _ => tower R 0) := by
  simp only [tower]
  exact (Flows.same fs (Indexing.fin (FastNat.const S _))).mono
    (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 4096))

theorem FastNat.fee (fs : FastNat S s) : FastNat S (fun i => Net.fee (s i)) :=
  ((FastNat.const S 133).mul fs).succ

theorem levelBudget (R : Encoder.Reader) (fk : FastNat S k) (tk : Tiny S k) (fs : FastNat S s) :
    Narrow S (fun i => 4096*Encoder.width R (k i)*Net.fee (s i)) :=
  (((FastNat.const S 4096).mul (fk.width R tk)).mul fs.fee).bits

theorem levelMono (R : Encoder.Reader) {i j : ℕ} (h : i ≤ j) (s : ℕ) :
    4096*Encoder.width R i*Net.fee s ≤ 4096*Encoder.width R j*Net.fee s := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end UnitaryQFT.Preprocessing.Wired.Printer
