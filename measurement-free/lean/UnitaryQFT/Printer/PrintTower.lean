import UnitaryQFT.Printer.PrintLevel

/-! We cache the list for one direction at a time. The previous level is smaller by a factor of four, so every intermediate list fits the final budget. -/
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

theorem HasPorts.tower (q : HasPorts S R) (fs : FastNat S s)
    (fk : FastNat S k) (tk : Tiny S k) :
    Flows S dir s (fun i => 4096*Encoder.width R (k i)) (fun i => Encoder.tower R (k i)) := by
  constructor
  · intro _
    apply Plans.iterate (t:=fun i j => (Encoder.tower R j).go (s i))
      (u:=fun i j => (Index.fin (Encoder.width R j)).bits (s i))
      (v:=fun i j => (Index.fin (extent R j)).bits (s i))
      (p:=fun i j => 4096*Encoder.width R j*Net.fee (s i))
      fk tk (levelBudget R fk tk fs)
      (fun i j _ => (NetworkSize.levels R j).go (s i))
      (fun i _ h => levelMono R h (s i)) (Budget.id S _)
    · intro T r l j fj hj
      have tj := (tk.pull l.toOver).le hj
      have a := fj.width R tj
      have b := fj.extent R tj
      have f := fs.pull l
      exact ⟨a.mul f,(Indexing.fin a).bits f,b.mul f,(Indexing.fin b).bits f⟩
    · exact (Flows.initial (dir:=none) R fs).go (by decide)
    · intro T r l j fj hj prev
      have tj := (tk.pull l.toOver).le (y:=j) fun i => (hj i).le
      apply ((q.pull l).next (dir:=some true) (fs.pull l) fj tj ?_).go (by decide)
      exact ⟨fun _ => prev,fun h => (h rfl).elim⟩
  · intro _
    apply Plans.iterate (t:=fun i j => (Encoder.tower R j).back (s i))
      (u:=fun i j => (Index.fin (extent R j)).bits (s i))
      (v:=fun i j => (Index.fin (Encoder.width R j)).bits (s i))
      (p:=fun i j => 4096*Encoder.width R j*Net.fee (s i))
      fk tk (levelBudget R fk tk fs)
      (fun i j _ => (NetworkSize.levels R j).back (s i))
      (fun i _ h => levelMono R h (s i)) (Budget.id S _)
    · intro T r l j fj hj
      have tj := (tk.pull l.toOver).le hj
      have a := fj.extent R tj
      have b := fj.width R tj
      have f := fs.pull l
      exact ⟨a.mul f,(Indexing.fin a).bits f,b.mul f,(Indexing.fin b).bits f⟩
    · exact (Flows.initial (dir:=none) R fs).back (by decide)
    · intro T r l j fj hj prev
      have tj := (tk.pull l.toOver).le (y:=j) fun i => (hj i).le
      apply ((q.pull l).next (dir:=some false) (fs.pull l) fj tj ?_).back (by decide)
      exact ⟨fun h => (h rfl).elim,fun _ => prev⟩

theorem HasPorts.encoder (q : HasPorts S R) (fs : FastNat S s)
    (e : Indexing S u) (hn : ∀ i, 0 < (u i).count) :
    Flows S dir s (fun i => Encoder.cap R * (u i).count)
      (fun i => Encoder.build R (u i)) := by
  have P : Map S (fun i => (padInto R (u i)).toFun) :=
    ⟨fun h _ hj => Fast.byValue (e.order.back.on h hj).val⟩
  have K := e.count.levelIndex R
  have H := Tiny.levelIndex R e.count
  apply ((Flows.inject (w:=fun i => padInto R (u i)) fs e P).link
    (q.tower fs K H) (Indexing.fin (K.width R H)) fs).mono
  intro i
  simp only [Index.fin,Encoder.cap,add_mul,one_mul,mul_assoc]
  have := width_ratio R (hn i)
  rw [add_mul] at this
  omega

end UnitaryQFT.Preprocessing.Wired.Printer
