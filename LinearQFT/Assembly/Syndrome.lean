import LinearQFT.Assembly.Traces
import LinearQFT.Classical.Batch
import LinearQFT.Memory.Feedback

/-!
Physical traces for both passes followed by classical decoding.
The program consumes the two observed records and the precomputed
tables, including on branches where the decoding guarantee does not apply.
-/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Factory Decoder Decoder.Graph DecodeRAM Matrix

variable {S : Set Wire} {P p m h d D : ℕ} {a : Mem}

def inspectTape (x y : Row) (m d : ℕ) (a : Mem) (o : Wires p h) :=
  passTape x y p (listing m d a) ++ checkTape y o

def readsTape (x y z : Row) (m d : ℕ) (a : Mem) (o : Checks p h) :=
  (inspectTape x y m d a o.1 ++ swapGroup x p m) ++ inspectTape x z m d a o.2 ++ swapGroup x p m

def correctionTape (x y z : Row) (d D : ℕ) (a : Mem) (o : Checks p h) :=
  readsTape x y z (4*h) d a o ++ fixGroup x (compactCompute a d D o)

def corrections (x y z : Row) (p h d D : ℕ) (a : Mem) : Traces :=
  traceOf (correctionTape (p := p) (h := h) x y z d D a)

def checks (y z : Row) (p h : ℕ) := pair (group y p h) (group z p h)

theorem inspect_correct (hk : carry ∈ S) (x y : Row) (p : ℕ) {G : Graph m h}
    (ht : Tables G a) (hr : G.Regular d) :
    Exec S (S ∪ Set.range (group y p h)) (pair (group x p m) (group y p h)) (group x p m)
      (inspect G p) (inspectTape (p := p) (h := h) x y m d a) := by
  have hc := (Exec.coherent (listing_correct hk x y p (listing_spec ht hr))).pre
    (Exec.read (check_correct y p h))
  exact hc.rename (G := inspect G p) (Equiv.refl (Wires p h))
    (fun _ => (Matrix.mul_assoc _ _ _).symm)

theorem reads_correct (hk : carry ∈ S) (x y z : Row) (p : ℕ) {G : Graph m h}
    (ht : Tables G a) (hr : G.Regular d) :
    Exec S (S ∪ Set.range (checks y z p h))
      (pair (pair (group x p m) (group y p h)) (group z p h)) (group x p m)
      (twoReads G p) (readsTape (p := p) (h := h) x y z m d a) := by
  have hfst := ((inspect_correct hk x y p ht hr).left (group z p h)).post
    (V := fun _ => onLeft (exchange p m) (Wires p h))
    (v := fun _ => swapGroup x p m)
    (fun _ => Exec.coherent ((swap_group_correct x p m).left (group z p h)))
  have hk' : carry ∈ S ∪ Set.range (group y p h) := .inl hk
  have hlast := (hfst.joint (inspect_correct hk' x z p ht hr)).post
    (V := fun _ => exchange p m) (v := fun _ => swapGroup x p m)
    (fun _ => Exec.coherent (swap_group_correct x p m))
  exact hlast.finish (by rw [Set.union_assoc,checks,pair_range])

theorem correcting_correct (ha : Arithmetic S p) (x y z : Row) (C : Code h)
    (ht : Tables C.graph a) :
    Exec S (S ∪ Set.range (checks y z p h))
      (pair (pair (group x p (4*h)) (group y p h)) (group z p h)) (group x p (4*h))
      (correcting C p) (correctionTape (p := p) (h := h) x y z C.d C.D a) := by
  have h' := ha.enlarge (Set.subset_union_left (t := Set.range (checks y z p h)))
  have hh := (reads_correct ha.mem x y z p ht C.regular).post
    (V := fun o => Factory.repair (estimate C o)) (v := fun o => fixGroup x (estimate C o))
    (fun o => Exec.coherent (fix_group_correct h' x (estimate C o)))
  apply hh.tape
  intro o
  simp only [correctionTape,compactCompute_eq C ht]

theorem controller_correct (ha : Arithmetic S p) (x y z : Row) (C : Code h)
    (ht : Tables C.graph a) :
    Realizes S (S ∪ Set.range (checks y z p h))
      (pair (group x p (4*h)) (checks y z p h)) (group x p (4*h))
      (controller C p) (corrections x y z p h C.d C.D a) :=
  (Realizes.layout (View.assoc _ _ _).symm).skip (correcting_correct ha x y z C ht).realizes

theorem inspect_budget (hp : p ≤ P) (h3 : 3 ≤ P) (x y : Row) (m d : ℕ) (a : Mem)
    (o : Wires p h) : Budget P (passGates p m h d) (inspectTape x y m d a o) := by
  have hl : (listing m d a).length = d*m := by
    simp [listing,List.length_flatMap,mul_comm]
  have hc := pass_budget h3 x y p (listing m d a)
  rw [hl] at hc
  exact hc.append (check_budget hp y o)

theorem reads_budget (hp : p ≤ P) (h3 : 3 ≤ P) (x y z : Row) (m d : ℕ) (a : Mem)
    (o : Checks p h) : Budget P (checkGates p m h d) (readsTape x y z m d a o) := by
  have hs := swap_group_budget (P := P) x p m
  exact ((((inspect_budget hp h3 x y m d a o.1).append hs).append
    (inspect_budget hp h3 x z m d a o.2)).append hs).enlarge (by unfold checkGates; omega)

theorem controller_budget (hp : p ≤ P) (h3 : 3 ≤ P) (x y z : Row) (h d D : ℕ) (a : Mem) :
    Within P (fixGates p (4*h) h d) (corrections x y z p h d D a) :=
  Within.all (fun o => (reads_budget hp h3 x y z (4*h) d a o).append
    (fix_group_budget x (compactCompute a d D o) hp h3))

end LinearQFT.Assembly
