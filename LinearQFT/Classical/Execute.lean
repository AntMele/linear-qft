import LinearQFT.External.Time

/-!
Input and output conventions. Measurement bits can be written directly
into their designated arrays. The functions that pack and unpack words
below state how these arrays are interpreted. No search for error labels
or successful outcomes is used.
-/

namespace LinearQFT.DecodeRAM
open Decoder Factory Resource RAM

variable {h m p : ℕ} {a : Mem} {G : Graph m h}

def inputBits (z : Fin h → Word p) : Cell :=
  fun k j => if hj : j < h then digit (z ⟨j,hj⟩).val k else 0

def outputWords (m p : ℕ) (x : Cell) (i : Fin m) : Word p :=
  ↑(∑ k : Fin p, 2^k.val * x k i)

theorem input_spec (z : Fin h → Word p) : Words (inputBits z) z :=
  fun _ _ i => by simp [inputBits]

theorem output_spec {x : Cell} {z : Fin m → Word p} (hz : Words x z) :
    outputWords m p x = z := by
  funext i
  have he : ∀ k : Fin p, x k i = digit (z i).val k := fun k => hz _ k.isLt i
  simp only [outputWords,he,binary_word,ZMod.natCast_zmod_val]

def record (a : Mem) (o : Checks p h) : Mem
  | .left => inputBits fun i => (o.1 i).1
  | .right => inputBits fun i => (o.1 i).2
  | .secondLeft => inputBits fun i => (o.2 i).1
  | .secondRight => inputBits fun i => (o.2 i).2
  | v => a v

theorem record_tables (ht : Tables G a) (o : Checks p h) : Tables G (record a o) :=
  ⟨ht.col,ht.row,ht.rowLen,ht.adjacent,ht.adjLen⟩

theorem record_inputs (a : Mem) (o : Checks p h) : Inputs (record a o) o :=
  ⟨input_spec (fun i => (o.1 i).1),input_spec (fun i => (o.1 i).2),
    input_spec (fun i => (o.2 i).1),input_spec (fun i => (o.2 i).2)⟩

def compute (a : Mem) (d D : ℕ) (o : Checks p h) : Batch p (4*h) :=
  let b := decoder.exec (shape (4*h) h p d D) (fun _ => 0) (record a o)
  fun i => (outputWords _ _ (b .firstAnswer) i,outputWords _ _ (b .labels) i)

theorem compute_eq (C : Decoder.Code h) (ht : Tables C.graph a) (o : Checks p h) :
    compute a C.d C.D o = estimate C o := by
  obtain ⟨hu,hv⟩ := decoder_spec C o (record_tables ht o) (record_inputs a o) (fun _ => 0)
  funext i
  exact Prod.ext (congrFun (output_spec hu) i) (congrFun (output_spec hv) i)

def solve (a : Mem) (d D : ℕ) (s : Fin h → Word p) :=
  let input := Function.update a Bank.syndrome (inputBits s)
  let b := stream.exec (shape (4*h) h p d D) (fun _ => 0) input
  outputWords (4*h) p (b .labels)

theorem solve_eq (C : Decoder.Code h) (ht : Tables C.graph a) (s : Fin h → Word p) :
    solve a C.d C.D s = C.dec s := by
  let input := Function.update a Bank.syndrome (inputBits s)
  have he : Unchanged a input := fun _ _ hn => Function.update_of_ne hn _ _
  have hx : Words (input .syndrome) s := by
    rw [show input .syndrome = inputBits s from Function.update_self _ _ _]
    exact input_spec _
  exact output_spec (stream_spec (he.tables ht) C.regular C.bounded hx (fun _ => 0)).2

end LinearQFT.DecodeRAM
