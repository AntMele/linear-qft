import UnitaryQFT.Printer.PrintGroups

/-! Each of the three groups uses the same encoder. A remainder modulo the row count gives the repeated input. -/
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
open Arguments

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Indexing.tripled (e : Indexing S u) :
    Indexing S (fun i => Arguments.tripled (u i)) := e.sum (e.sum e)

theorem Flows.reverse (a : Flows S none s g c) :
    Flows S none s g (fun i => reverseNet (c i)) :=
  ⟨fun _ => a.back (by decide),fun _ => a.go (by decide)⟩

theorem Flows.three {l : ∀ i, Net (Encoding.Group (I i)) (J i)}
    (a : Flows S none s g l) (fs : FastNat S s) (e : Indexing S u) (f : Indexing S v) :
    Flows S none s (fun i => 48*(u i).count+3*g i+5*(v i).count)
      (fun i => Arguments.three (u i) (v i) (l i)) := by
  have E := (indexBool S).prod e
  have V (t : Fin 3) : Flows S none s
      (fun i => (group (u i)).count+g i+(group (u i)).count)
      (fun i => block (u i) (l i) t) := by
    have X : Map S (fun i => (includeGroup (R:=I i) t).toFun) :=
      ⟨fun _ _ h => (Fast.constant _ t).pair h⟩
    exact (Flows.inject (w:=fun i => includeGroup (R:=I i) t) (dir:=none) fs E X).reverse.link a E fs
  apply ((V 0).split ((V 1).split (V 2) e.groups f f fs) e.groups f (f.sum f) fs).mono
  intro i
  simp only [groupIndex,Index.fin,Index.prod,Index.sum,group]
  omega

theorem Flows.repeated {w : ∀ i, J i → I i} (fs : FastNat S s) (e : Indexing S v)
    (a : Map S w) :
    Flows S none s (fun i => (tripled (v i)).count)
      (fun i => repeatNet (v i) (w i)) := by
  have C (k : Fin 3) : Map S (fun i => fun j : J i => (k,true,w i j)) :=
    (Map.const _ (Fast.constant S k)).pair ((Map.const _ (Fast.fixed S true)).pair a)
  exact Flows.edges fs e.tripled ((C 1).elim ((C 2).elim (C 0))) (Map.refl _ _)

theorem FastNat.mask (R : Encoder.Reader) (fn : FastNat S n) :
    Indexing S (fun i => maskOrder R (n i)) :=
  (Indexing.fin (((FastNat.const S 2).mul (fn.span R)).output R)).tripled

theorem HasPorts.three (q : HasPorts S R) (fs : FastNat S s)
    (fn : FastNat S n) (hn : ∀ i, 0 < n i) :
    Flows S none s (fun i => 48*span R (n i)+3*(Encoder.cap R*(2*span R (n i)))+
      5*Encoder.output R (2*span R (n i)))
      (fun i => Arguments.three (Index.fin _) (Index.fin _) (cross R (n i))) := by
  have E := Indexing.fin (fn.span R)
  have V := Indexing.fin (((FastNat.const S 2).mul (fn.span R)).output R)
  apply (q.encoder fs ((indexBool S).prod E) _).three fs E V
  intro i
  change 0 < 2*span R (n i)
  have := hn i
  unfold span
  omega

theorem FastNat.repeated (R : Encoder.Reader) (fs : FastNat S s)
    (fn : FastNat S n) (hn : ∀ i, 0 < n i) :
    Flows S none s (fun i => (maskOrder R (n i)).count)
      (fun i => repeatNet (Index.fin _) (cycle R (hn i))) := by
  have V := Indexing.fin (((FastNat.const S 2).mul (fn.span R)).output R)
  apply Flows.repeated (w:=fun i => cycle R (hn i)) fs V
  exact ⟨fun h _ t => Fast.byValue (t.val.mod ((fn.span R).pull h))⟩

end UnitaryQFT.Preprocessing.Wired.Printer
