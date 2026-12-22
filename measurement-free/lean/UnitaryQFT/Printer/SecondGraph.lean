import UnitaryQFT.Printer.SplitNet

/-! The product encoder has its own graph reader. Its queries occupy the even slots after the eleven seed pages. -/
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

def HasPorts (S : Frame) (R : Encoder.Reader) : Prop :=
  ∀ i p (x : Fin (Encoder.width R (p+1))) (k : Fin 1024),
    S.bank i (2*(2*Encoder.width R (p+1)+11)+1) (1024*x.val+k.val) = (neighbor R p x k).val

theorem HasPorts.pull (q : HasPorts S R) (l : Along T S r) : HasPorts T R := by
  intro i p x k
  rw [← l.tables]
  exact q _ _ _ _

def panelsBank (t : Layer.Settings) (p : ℕ) (b : Bank) : Bank :=
  PreparedBank.load t p (withGraph t.product.outer.z.reader b)

theorem panelsBank_ready (t : Layer.Settings) (fp : FastNat S p) (tp : Tiny S p)
    (hp : ∀ i, t.start ≤ p i) (next : S → Bank)
    (he : ∀ i, S.bank i = panelsBank t (p i) (next i)) :
    InputsReady S t p ∧ HasPorts S t.product.outer.z.reader := by
  refine ⟨PreparedBank.ready t fp tp hp (fun i => withGraph t.product.outer.z.reader (next i)) he,?_⟩
  intro i l x k
  let R := t.product.outer.z.reader
  let m := 2*Encoder.width R (l+1)
  have read (j : ℕ) : S.bank i (2*(j+11)+1) = withGraph R (next i) j := by
    funext y
    rw [he,panelsBank,PreparedBank.load,withGraph,if_neg (by omega),
      show (2*(j+11)+1)/2 = j+11 by omega]
    rfl
  rw [read,withGraph,if_pos (by omega)]
  exact graphQuery_eq ..

theorem HasPorts.edges (q : HasPorts S R) (fk : FastNat S k) (tk : Tiny S k) :
    Map S (fun i => fun x : Fin (Encoder.width R (k i+1)) × Fin 1024 => neighbor R (k i) x.1 x.2) := by
  have large := fk.succ.width R tk.inc
  have small := fk.width R tk
  constructor
  intro T r l j hj
  apply Fast.byValue
  let x := ((FastNat.const T 2).mul (((FastNat.const T 2).mul (large.pull l)).add (.const T 11))).succ
  let y := ((FastNat.const T 1024).mul hj.fst.val).add hj.snd.val
  have e : (fun i => T.bank i (2*(2*Encoder.width R (k (r i)+1)+11)+1)
      (1024*(j i).1.val+(j i).2.val)) =
      (fun i => (neighbor R (k (r i)) (j i).1 (j i).2).val) :=
    funext fun i => (q.pull l) i _ _ _
  rw [← e]
  apply x.read y
  rw [e]
  exact (small.pull l).bits.le (fun i => (Fin.isLt _).le)

theorem HasPorts.compressor (q : HasPorts S R) (fs : FastNat S s)
    (fk : FastNat S k) (tk : Tiny S k) :
    Flows S dir s (fun i => 1024*Encoder.width R (k i+1))
      (fun i => compressorNet R (k i)) := by
  simp only [fill_eq]
  apply (Flows.edges fs ((Indexing.fin (fk.succ.width R tk.inc)).prod
    (Indexing.fin (.const S 1024))) (l:=fun _ => Prod.fst)
      ⟨fun _ _ h => h.fst⟩ (q.edges fk tk)).mono
  intro i
  simp [Index.prod,Index.fin,Nat.mul_comm]

end UnitaryQFT.Preprocessing.Wired.Printer
