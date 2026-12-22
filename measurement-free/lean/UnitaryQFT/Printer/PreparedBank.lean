import UnitaryQFT.Printer.Header

/-! The tables read by both batches are built from the output of the seed algorithm. The address of each field is independent of the width. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
variable {l : ∀ i, Calibration.Lists (s i)} {u : S → Calibration.Cuts}

structure PreparedBank where
  dimensions : Page
  product : GatePages
  transforms : GatePages
  mean : TwoPages
  forward : TwoPages

namespace PreparedBank

def fill {s : ℕ} (p : ℕ) (q : Bootstrap.Pair s) : PreparedBank :=
  let v := q.output
  let l := q.circuits
  ⟨header l v.layer.cuts, GatePages.fill l.product, GatePages.fill l.fourier,
    TwoPages.fill ⟨v.mean,v.argument⟩ p s, TwoPages.fill ⟨v.forward,v.argument⟩ p s⟩

def bank (a : PreparedBank) (next : Bank) : Bank
  | 0 => a.dimensions.atIndex
  | 1 => a.product.tag.atIndex
  | 2 => a.product.first.atIndex
  | 3 => a.product.second.atIndex
  | 4 => a.transforms.tag.atIndex
  | 5 => a.transforms.first.atIndex
  | 6 => a.transforms.second.atIndex
  | 7 => a.mean.large.atIndex
  | 8 => a.mean.small.atIndex
  | 9 => a.forward.large.atIndex
  | 10 => a.forward.small.atIndex
  | n+11 => next n

def load (t : Layer.Settings) (p : ℕ) (next : Bank) : Bank :=
  withGraph t.product.machine.net.reader
    ((fill p (t.product.outer.inputs p).out).bank next)

theorem ready (t : Layer.Settings) (fp : FastNat S p) (tp : Tiny S p)
    (hp : ∀ i, t.start ≤ p i) (next : S → Bank)
    (he : ∀ i, S.bank i = load t (p i) (next i)) : InputsReady S t p := by
  let z (i : S) := (t.product.outer.inputs (p i)).out
  let a (i : S) := fill (p i) (z i)
  have read (k : ℕ) (i : S) (j : ℕ) :
      S.bank i (2*k+1) j = (a i).bank (next i) k j := by
    rw [he,load,withGraph,if_neg (by omega),show (2*k+1)/2 = k by omega]
  have E (i : S) := t.product.outer.valid (p i) (t.product.ok.trans (t.ok.trans (hp i)))
  have V (i : S) : (z i).circuits.Valid t.widthConstant := (E i).2.1
  have U (i : S) : (z i).output.layer.cuts.Valid (Fourier.resolution (p i)) :=
    selector (E i).2.2
  obtain ⟨X,Y⟩ := readHeader (fp.side t.widthConstant tp) fp tp V U
    (read 0) ⟨read 1,read 2,read 3⟩ ⟨read 4,read 5,read 6⟩
  refine ⟨withGraph_ok S _ (fun i => (a i).bank (next i)) he,X,Y,?_,?_⟩
  · exact TwoPages.access (d:=7) ⟨read 7,read 8⟩
  · exact TwoPages.access (d:=9) ⟨read 9,read 10⟩

def entries (a : PreparedBank) :=
  a.dimensions.data.size +
    (a.product.tag.data.size+a.product.first.data.size+a.product.second.data.size) +
    (a.transforms.tag.data.size+a.transforms.first.data.size+a.transforms.second.data.size) +
    a.mean.entries + a.forward.entries

theorem size (t : Layer.Settings) {p : ℕ} (hp : t.start ≤ p) :
    (fill p (t.product.outer.inputs p).out).entries ≤ (6*t.widthConstant+40)*2^p := by
  let z := (t.product.outer.inputs p).out
  have V : z.circuits.Valid t.widthConstant :=
    (t.product.outer.valid p (t.product.ok.trans (t.ok.trans hp))).2.1
  have F := t.product.valid p (t.ok.trans hp)
  have G := F.short.trans (Nat.lt_two_pow_self (n:=p)).le
  have E := Nat.mul_le_mul_left t.widthConstant G
  have X := V.prod_length.trans E
  have Y := V.fourier_length.trans E
  have A := TwoPages.entry_bound ⟨z.output.mean,z.output.argument⟩ F
  have B := TwoPages.entry_bound ⟨z.output.forward,z.output.argument⟩ F
  have P : 0 < 2^p := by positivity
  change (fill p z).entries ≤ _
  rw [add_mul,mul_assoc]
  have hd : (header z.circuits z.output.layer.cuts).data.size = 8 := rfl
  simp only [fill,entries,GatePages.fill,hd,Page.fill,Array.size_ofFn]
  omega

end PreparedBank

end UnitaryQFT.Preprocessing.Wired.Printer
