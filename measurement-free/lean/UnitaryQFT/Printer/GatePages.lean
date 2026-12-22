import UnitaryQFT.Printer.LayerProgram

/-! A short list of seed gates is stored in three arrays. Reading an entry takes three indexed reads and two comparisons. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}

theorem Page.Loaded.get {d : ℕ} {a : S → Page} (q : Loaded S d a) (fj : FastNat S j)
    (hn : Narrow S n) (he : ∀ i, (a i).atIndex (j i) = n i) : FastNat S n := by
  have E : (fun i => S.bank i (2*d+1) (j i)) = n :=
    funext fun i => (q i _).trans (he i)
  rw [← E]
  apply (FastNat.const S _).read fj
  rw [E]
  exact hn

structure GatePages where
  tag : Page
  first : Page
  second : Page

namespace GatePages

variable {N : ℕ} {gs : ∀ i, Gate (n i)} {ls : ∀ i, List (Gate (n i))}

def op : Gate N → ℕ
  | .H _ => 0
  | .T _ => 1
  | .CNOT _ _ _ => 2

def left : Gate N → Fin N
  | .H j | .T j | .CNOT j _ _ => j

def right : Gate N → Fin N
  | .H j | .T j | .CNOT _ j _ => j

theorem decoded (u : FastNat S (fun i => op (gs i)))
    (v : Fast S (fun i => left (gs i))) (w : Fast S (fun i => right (gs i))) :
    Fast S gs := by
  apply Fast.branch (P:=fun i => op (gs i) = 0) (u.eq (.const S 0))
  · intro T r l h
    have e : (fun i => gs (r i)) = fun i => Gate.H (left (gs (r i))) := by
      funext i
      have a := h i
      revert a
      cases gs (r i) <;> simp [op,left]
    rw [e]
    exact (v.pull l).hadamard
  · intro T r l h
    apply Fast.branch (P:=fun i => op (gs (r i)) = 1) ((u.pull l).eq (.const T 1))
    · intro U f m k
      have e : (fun i => gs (r (f i))) = fun i => Gate.T (left (gs (r (f i)))) := by
        funext i
        have a := k i
        revert a
        cases gs (r (f i)) <;> simp [op,left]
      rw [e]
      exact ((v.pull l).pull m).phase
    · intro U f m k
      have c (i : U) : left (gs (r (f i))) ≠ right (gs (r (f i))) := by
        have a := h (f i)
        have b := k i
        revert a b
        cases gs (r (f i)) <;> simp [op,left,right]
        assumption
      have e : (fun i => gs (r (f i))) =
          fun i => Gate.CNOT (left (gs (r (f i)))) (right (gs (r (f i)))) (c i) := by
        funext i
        generalize_proofs h'
        revert h'
        cases gs (r (f i)) <;> simp [left,right]
      rw [e]
      exact ((v.pull l).pull m).cnot ((w.pull l).pull m) c

def fill (l : List (Gate N)) : GatePages :=
  ⟨Page.fill l.length (fun j => op (l.get j)),
   Page.fill l.length (fun j => (left (l.get j)).val),
   Page.fill l.length (fun j => (right (l.get j)).val)⟩

def Stored (S : Frame) (d : ℕ) (v : S → GatePages) : Prop :=
  Page.Loaded S d (fun i => (v i).tag) ∧
  Page.Loaded S (d+1) (fun i => (v i).first) ∧
  Page.Loaded S (d+2) (fun i => (v i).second)

theorem lists {d : ℕ} (a : Stored S d (fun i => fill (ls i)))
    (fn : FastNat S n) (fl : FastNat S (fun i => (ls i).length)) :
    Lists S (fun i => (ls i).length) ls := by
  have e : (fun i => (List.finRange (ls i).length).map (ls i).get) = ls := by
    funext i
    rw [← List.ofFn_eq_map,List.ofFn_get]
  have X : Map S (fun i => (ls i).get) := by
    constructor
    intro T r l j hj
    apply decoded
    · apply (a.1.pull l).get hj.val
      · apply (FastNat.const T 2).bits.le
        intro i
        cases (ls (r i)).get (j i) <;> simp [op]
      · intro i
        exact Page.at_fill _ _ _
    · apply Fast.byValue
      apply (a.2.1.pull l).get hj.val
      · exact (fn.pull l).bits.le fun i => (left _).isLt.le
      · intro i
        exact Page.at_fill _ _ _
    · apply Fast.byValue
      apply (a.2.2.pull l).get hj.val
      · exact (fn.pull l).bits.le fun i => (right _).isLt.le
      · intro i
        exact Page.at_fill _ _ _
  have h := (Lists.range fl).map X
  rw [e] at h
  exact h

end GatePages

end UnitaryQFT.Preprocessing.Wired.Printer
