import UnitaryQFT.Printer.PrintRouting
import UnitaryQFT.Printer.AllLayers
import UnitaryQFT.Printer.PrintRefinement
import UnitaryQFT.Printer.LayerProgram
import UnitaryQFT.Printer.GraphBank
import UnitaryQFT.Printer.Threshold
import UnitaryQFT.Sandwich.Algorithm
import UnitaryQFT.Payment.Ratio
import UnitaryQFT.Distant.Generate
import UnitaryQFT.Probes.Effect
import UnitaryQFT.BitPairs.Bound
import UnitaryQFT.Aligned.Ready
import UnitaryQFT.Quotients.Generate
import UnitaryQFT.Circle.Average
import UnitaryQFT.Multiplicity.Generate
import UnitaryQFT.Tiles.Finish
import UnitaryQFT.Crossing.Normalize
import UnitaryQFT.Banks.Generate
import UnitaryQFT.Words.Generate
import UnitaryQFT.Routing.Generate
import UnitaryQFT.Gaps.Generate
import UnitaryQFT.Drawing.Fixed
import UnitaryQFT.Gather.Generate
import UnitaryQFT.Strips.Tickets
import UnitaryQFT.Replicate.Generate
import UnitaryQFT.Layer.Generate
import UnitaryQFT.Correction.Generate
import UnitaryQFT.Digits.Verified
import UnitaryQFT.Select.Parameters
import UnitaryQFT.Order.Hits
import UnitaryQFT.Compact.Bound
import UnitaryQFT.SeedMaker.Tables
import UnitaryQFT.Small.Trial
import UnitaryQFT.Inner.Stage
import UnitaryQFT.Payloads.Certified
import UnitaryQFT.Pivots.Bounds
import UnitaryQFT.BitPlans.Sampler
import UnitaryQFT.Arguments.Certified
import UnitaryQFT.Encoder.Traffic
import UnitaryQFT.Logic.Edges
import UnitaryQFT.Wired.Batch
import UnitaryQFT.Bootstrap.Tables
import UnitaryQFT.GraphProgram.Verified
import UnitaryQFT.Amplifier.Generate
import UnitaryQFT.Listing.Read
import UnitaryQFT.Classical.SelectSeed
import UnitaryQFT.Classical.Repeated
import UnitaryQFT.Recenter.Generate

/-! Small execution tests. The proof audit is independent of these examples. -/
open UnitaryQFT.Preprocessing

private def controlledH : List (Gate 2) :=
  List.replicate 6 (.T 1) ++ [.H 1] ++ List.replicate 7 (.T 1) ++
    [.CNOT 0 1 (by decide), .T 1, .H 1, .T 1, .T 1]

private def pairQft : List (Gate (2*1+0)) :=
  [.H 1, .T 1, .T 0, .CNOT 1 0 (by decide)] ++ List.replicate 7 (.T 0) ++
  [.CNOT 1 0 (by decide), .H 0] ++ Listing.exchange 0 1 (by decide)

private def check (tag : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError ("Failed " ++ tag))
  IO.println ("Passed " ++ tag)

/- A four-bit Fourier circuit with two rotations omitted.
   It uses wire 4 to compute, phase and uncompute the AND of 3 and 1. -/
private def cphase (i j : Fin 5) (h : i ≠ j) : List (Gate 5) :=
  [.T i,.T j,.CNOT i j h] ++ List.replicate 7 (.T j) ++ [.CNOT i j h]

private def andBit : List (Gate 5) :=
  [.H 4,.CNOT 1 4 (by decide)] ++ List.replicate 7 (.T 4) ++
  [.CNOT 3 4 (by decide),.T 4,.CNOT 1 4 (by decide)] ++ List.replicate 7 (.T 4) ++
  [.CNOT 3 4 (by decide),.T 1,.T 4,.H 4,.CNOT 3 1 (by decide),.T 3] ++
  List.replicate 7 (.T 1) ++ [.CNOT 3 1 (by decide)]

private def fourBit : List (Gate (4+1+0)) :=
  [.H 3] ++ cphase 3 2 (by decide) ++ andBit ++ [.T 4] ++ andBit ++
  [.H 2] ++ cphase 2 1 (by decide) ++ [.H 1] ++ cphase 1 0 (by decide) ++
  [.H 0,.CNOT 0 3 (by decide),.CNOT 3 0 (by decide),.CNOT 0 3 (by decide),
   .CNOT 1 2 (by decide),.CNOT 2 1 (by decide),.CNOT 1 2 (by decide)]

/- The omitted phases give β = (5 + X^13 + X^14 + X^15)/8 at X = exp(2πi/16).
   With h = (2158 + 620 X^4)/4096, expand 3 hβ - 4 (hβ)² conj(hβ)
   modulo X^8 + 1 and clear the denominator 2^45. -/
private def expected : List ℤ :=
  [27656281814336, -829795153088, -208537784640, 437724749248,
   8793697866304, -4654397806528, -4193254158720, -3819144619008]

/-- An independent small state-vector evaluator for long lists on very few wires.
The common denominator doubles at each gate. -/
private def amplitude {n : ℕ} (gs : List (Gate n)) (x y : ℕ) : Exact.Coeff :=
  let ids := (List.range (2^n)).toArray
  let init := ids.map fun i => if i == y then Exact.Coeff.one else Exact.Coeff.zero
  let out := gs.foldl (fun u gate =>
    let read := fun j => u[j]?.getD Exact.Coeff.zero
    ids.map fun i =>
      match gate with
      | .H j =>
        let other := read (i ^^^ (1 <<< j.val))
        let a := read i
        (other.add (if i.testBit j then a.neg else a)).times Exact.Coeff.H
      | .T j =>
        if i.testBit j then (read i).times Exact.Coeff.T else (read i).scale 1
      | .CNOT j k _ =>
        (read (if i.testBit j then (i ^^^ (1 <<< k.val)) else i)).scale 1) init
  out[x]?.getD Exact.Coeff.zero

private def addressAnswers (n m q u : ℕ) (h : n+m ≤ 2^u)
    (z : Wired.Order.Table n m q Bool) : Fin m → Bool :=
  Wired.Order.query Wired.boolOrder q h z

private def inverseChecks : IO Unit := do
  check "the calibration threshold is the lower neighbor of the fixed rational"
    ((List.range 42).all fun p =>
      let k := Wired.Correction.cut p
      decide (378*k ≤ 317*2^p ∧ 317*2^p < 378*(k+1)))
  let testPrefix := Wired.Slot.sorted (p:=3) (K:=4) 5
  check "the inverse sampler allows equal indices and ignores the inactive suffix"
    (testPrefix (2,![0,0,4,0]) && !testPrefix (3,![0,0,4,0]) && !testPrefix (2,![0,1,5,0]))
  let debit := Wired.Unary.length (b:=10) 3 (2,3,7)
  check "the sampler deducts all previously sampled bits from the zero prefix"
    (debit.val == 259)
  let phaseFlag := Wired.Slot.report
  check "an accepted three-quarter turn and a rejected sample have distinct flags"
    (phaseFlag ((true,true),true,3) == ((false,true),true) &&
     (phaseFlag ((true,false),true,3)).1.1 &&
     phaseFlag ((false,false),false,3) == ((false,false),false))

private def fourierChecks : IO Unit := do
  let cutsFourier : Calibration.Cuts := ⟨1,2,3⟩
  let choices := (List.range 4).map fun i =>
    Wired.Layer.which cutsFourier (i : LinearQFT.Word 2)
  check "the Fourier selector assigns all four phases in order"
    (choices == [((false,false),false),((false,true),false),
      ((false,false),true),((false,true),true)])
  let original := Wired.Layer.seed (s:=1) (w:=0) (a:=1) pairQft
  check "exposing the seed workspace preserves every gate"
    (Wired.compile original (Wired.Layer.seedOrder 1 0 1) == pairQft)
  check "the final Fourier comparison rounds 95 over 126 down"
    (Wired.Layer.cutoff 10 == 772)

private def copyChecks : IO Unit := do
  let copies : Wired.Replicate.Data 4 3 Bool :=
    (![true,true,true,false],![(3,false),(2,true),(0,false),(5,true)])
  let pairs := Wired.Replicate.downs copies
  check "the smaller call sees one pair from each nonempty selected row"
    ((List.finRange 4).map pairs.1 == [true,true,false,false] &&
      (pairs.2 0).1 == 1 && (pairs.2 1).1 == 1)
  let half : Wired.Replicate.Data 2 3 Bool :=
    (![true,true],![(0,false),(0,true)])
  let all := Wired.Replicate.combine copies half
  check "the two pairs return ranks zero and one and the odd row adds rank two"
    (((List.finRange 8).filter all.1).map all.2 ==
      [(2,false),(0,false),(0,true),(1,false),(1,true)])

  let r : Wired.Gather.Reducer (List ℕ) :=
    ⟨[],List.append,List.nil_append,List.append_nil,List.append_assoc⟩
  let response : Fin 8 → List ℕ := fun i => [i.val]
  let folded := Wired.Gather.combineBack (n:=2) r copies
    (fun f => ![f 0,f 1,[],[]]) response
  check "the odd rank follows both children even when its physical slot comes first"
    ((List.finRange 4).map folded == [[4,6,0],[5,7],[],[]])
  check "consecutive ranks are paired in order"
    (r.scan (r.group2 (fun n => [n])) 3 == [0,1,2,3,4,5])

private def stripChecks : IO Unit := do
  let eighth := (Wired.Strips.prepare 3 0).out
  let imaginary := (Wired.Strips.prepare 2 0).out
  check "the eighth turn has a smaller real increment than imaginary increment"
    (eighth.main.re < 0 && eighth.main.im > -eighth.main.re)
  check "the quarter turn has opposite real and imaginary increments"
    (imaginary.main.im > 0 && imaginary.main.re == -imaginary.main.im)

private def drawChecks : IO Unit := do
  let pair : Wired.Strips.Grid 2 2 := (3,3)
  let right : Fin 3 → Wired.Strips.Grid 2 2 := ![(0,1),(1,0),(2,2)]
  let tie : Fin 3 → Wired.Strips.Grid 2 2 := ![(0,1),(0,1),(1,2)]
  let outside : Fin 3 → Wired.Strips.Grid 2 2 := ![(0,1),(1,1),(2,3)]
  check "the rectangle accepts strictly increasing points"
    (Wired.Drawing.check (pair,right))
  check "equal keys and points on the excluded top edge are rejected"
    (!Wired.Drawing.check (pair,tie) && !Wired.Drawing.check (pair,outside))
  let larger := Wired.Drawing.single (7 : LinearQFT.Word 3) false
  let smaller := Wired.Drawing.single (2 : LinearQFT.Word 3) true
  check "the largest possible key has a distinct upper endpoint"
    ((Wired.Drawing.link smaller larger).2.1.val == 8 &&
      !(Wired.Drawing.link smaller larger).2.2.1 && (Wired.Drawing.link larger smaller).2.2.1)
  check "the record preserves the long-coefficient flag"
    ((Wired.Drawing.link smaller larger).2.2.2 && (Wired.Drawing.link larger smaller).2.2.2)

private def gapChecks : IO Unit := do
  let gaps : Wired.Gaps.Source 5 3 := (1,![7,1,7,1,7])
  let firstMask := Wired.Gaps.run gaps
  check "the counter only reloads at a selected row"
    (firstMask.1 == 0 && (List.finRange 5).map firstMask.2 == [false,true,false,true,false])
  check "the last distance must end exactly at the boundary"
    ((Wired.Gaps.run (m:=5) (w:=3) (1,![7,1,7,2,7])).1 == 1)
  check "the empty mask selects no rows"
    (Wired.Gaps.pop (Wired.Gaps.run (m:=5) (w:=3) (5,![2,2,2,2,2])).2 == 0)
  check "the tape computes the same marks and final counter"
    (Wired.Gaps.result (Wired.Gaps.tape gaps) == firstMask)

private def routingChecks : IO Unit := do
  let y : Wired.Lottery.Form 1 4 := fun _ => some (.inl 8)
  let jobs : Wired.Events.Jobs 8 6 2 2 := (fun _ => true,fun i => (i.val,(3,3),false))
  let short : Wired.Events.Rolls 8 6 2 2 := fun _ => ((false,(false,false),31),0,1)
  let long : Wired.Events.Rolls 8 6 2 2 := fun _ => ((true,(true,false),31),0,1)
  check "the eight constant terms pay for the row and its eight choices"
    (Wired.Events.debit 6 jobs short == 48 && Wired.Events.spent y jobs short == 42)
  check "the first six padding bits must all vanish"
    (Wired.Events.passes 6 y jobs short 64 && !Wired.Events.passes 6 y jobs short 32)
  check "a correction is rejected when its price cannot cover the sampled bits"
    (!Wired.Events.passes 5 y jobs short 0)
  check "an oversized digit request is rejected even with zero padding"
    (!Wired.Events.passes 6 y jobs long 0)
  check "only occupied long terms request a nonzero digit position"
    (Wired.Digits.load (Wired.Routing.query 7 true (long 0).1) == 31 &&
     Wired.Digits.load (Wired.Routing.query 7 true (short 0).1) == 0 &&
     Wired.Digits.load (Wired.Routing.query 7 false (long 0).1) == 0)

private def wordChecks : IO Unit := do
  let halves := Wired.Words.inputPins 2 3
  let outputs := Wired.Words.outputPins 2 3
  check "the first two input bits sit above the three-bit register"
    ((halves (.inl (0 : Fin 2))).val == 3 && (halves (.inr (2 : Fin 3))).val == 2)
  check "the high input register becomes the low output register"
    ((outputs (.inl (1 : Fin 2))).val == 1 && (outputs (.inr (0 : Fin 3))).val == 2)
  check "twelve four-bit subwords fill a 48-bit transform"
    (Wired.Words.amount 4 11 == 48)
  let padding := Wired.Words.embedPins 2 3 2 8
  check "padding the denominator shifts just the first argument"
    (match padding (.inl (1,(2 : Fin 8))), padding (.inl (1,(3 : Fin 8))), padding (.inr (0,(0 : Fin 8))) with
    | .inl false, .inr (i,.inl j), .inr (k,.inr l) =>
      i.val == 1 && j.val == 0 && k.val == 0 && l.val == 0
    | _, _, _ => false)

private def bankChecks : IO Unit := do
  let sl := Wired.Banks.slots 3 1 true
  let sr := Wired.Banks.slots 3 1 false
  let i : Fin 2 × (Fin 3 ⊕ Fin 3) := (0, .inl 1)
  check "the first input word becomes the least significant output word"
    ((sl i).val == 10 && (sr i).val == 1)
  check "the control after the last word is padded with zero"
    (match Wired.Banks.successor 3 1 (1,(2 : Fin 3)) with
     | .inl false => true
     | _ => false)
  check "the odd layer copies the high half starting with the second pair"
    (match Wired.Banks.tagPins 6 2 (0,(1 : Fin 3)) with
     | .inr (z,.inl h) => z.val == 1 && h.val == 4
     | _ => false)

private def crossingChecks : IO Unit := do
  let lastBin : Wired.Crossing.Point 4 8 := (23,true,7,128)
  let duplicate : Wired.Crossing.Point 4 8 := (23,false,7,128)
  let excess : Wired.Crossing.Point 4 8 := (23,true,7,129)
  check "the midpoint is included once, with negative sign"
    (decide (Wired.Crossing.valid lastBin) && !decide (Wired.Crossing.valid duplicate) &&
      !decide (Wired.Crossing.valid excess) && Wired.Crossing.magnitude lastBin == 128)
  check "the direct and shortened kernels meet at the threshold"
    (Wired.Crossing.bits 4 8 64 == 64 && Wired.Crossing.bits 4 9 64 == 63 &&
     Wired.Crossing.excess 4 9 == 0 && Wired.Crossing.excess 4 10 == 1)
  check "the first slot also pays for drawing the degree and the constant term"
    (Wired.Crossing.ask 4 128 0 + 10 == Wired.Crossing.ask 4 128 1)
  check "crossing counts saturate at the width of one interval"
    (Wired.Crossing.quota 8 3 == 3 && Wired.Crossing.quota 8 18 == 16)

private def tableChecks : IO Unit := do
  let longQueries : Wired.Select.Input 8 4 3 := (165,![0,6,2,7])
  let shortQueries : Wired.Select.Input 2 4 1 := (2,![0,1,1,0])
  let which : Wired.Compact.Marks 4 := ![true,true,false,false]
  let selected := Wired.Select.combine
    (which, Wired.Select.extract longQueries, Wired.Select.extract shortQueries)
  check "each slot receives the bit from the indicated short or long table"
    ((List.finRange 4).map selected == [true,false,true,false])

  let dt : Wired.Digits.Data :=
    (⟨⟨fun _ => ⟨-1,2⟩,3⟩,⟨64,-32⟩⟩)
  let a1 : Wired.Digits.Cell 3 := (true,0,(false,true),2)
  let a2 : Wired.Digits.Cell 3 := (true,0,(false,false),2)
  let a3 : Wired.Digits.Cell 3 := (false,0,(true,true),2)
  let tab := Wired.Digits.tableBit dt 3 1 2
  check "the same digit is accepted only with its correct sign"
    (tab (Wired.Digits.address 1 2 a1) && !tab (Wired.Digits.address 1 2 a2))
  check "the argument and the coefficient use distinct rows"
    (tab (Wired.Digits.address 1 2 a3) &&
      !tab (Wired.Digits.address 1 2 (p:=3) (true,0,(true,true),2)))

private def tileChecks : IO Unit := do
  let row : Wired.Crossing.Point 4 16 := (3,false,9,65)
  let shot : Wired.Tiles.Tap 4 16 := ((true,row),(true,8,7))
  check "the signed average uses the triangular test and the high exponent bit"
    (Wired.Tiles.pass false shot && Wired.Tiles.signBit false shot &&
      (Wired.Tiles.key false shot).2.val == 65543)
  check "the direct and shortened averages treat equal random indices differently"
    (!Wired.Tiles.pass false ((true,row),false,7,7) &&
      Wired.Tiles.pass true ((true,row),false,7,7))
  check "an inactive row has exponent zero"
    ((Wired.Tiles.key true ((false,row),true,1,7)).2.val == 0)
  let draw : Wired.Crossing.Draw 4 16 := (row,1,0)
  let testTape : Wired.Crossing.Tape 2 4 16 := (0,1,0,![1,0],![0,0],![draw,draw])
  check "a full budget is accepted and ignores the last unused entry"
    (Wired.Tiles.bill testTape == 2 && Wired.Tiles.accepted 2 testTape)
  let excess : Wired.Crossing.Tape 2 4 16 := (0,1,1,![1,1],![0,0],![draw,draw])
  check "a sorted list cannot exceed the geometric work budget"
    (Wired.Tiles.bill excess == 4 && !Wired.Tiles.accepted 2 excess)

private def multiplicityChecks : IO Unit := do
  let degrees : Wired.Multiplicity.ListOf 4 3 := ![0,2,0,3]
  let answer : Wired.Multiplicity.ListOf 5 3 := ![2,2,1,0,0]
  let rival : Wired.Multiplicity.ListOf 5 3 := ![3,1,1,0,0]
  check "the counts 3, 2 and two empty groups give multiplicities 2, 2, 1"
    (Wired.Multiplicity.valid (d:=2) (by decide) 3 (degrees,answer))
  check "a decreasing list with the right sum can still fail the corner test"
    (Wired.Multiplicity.falling rival && Wired.Multiplicity.degree rival == 5 &&
      !Wired.Multiplicity.valid (d:=2) (by decide) 3 (degrees,rival))
  let short : Wired.Multiplicity.ListOf 4 3 := ![0,1,0,1]
  let junk : Wired.Multiplicity.ListOf 5 3 := ![2,0,5,7,3]
  check "unused entries after the total degree have no effect"
    (Wired.Multiplicity.valid (d:=2) (by decide) 3 (Wired.Multiplicity.clipped (short,junk)))
  check "a positive degree can saturate the budget but cannot exceed it"
    (Wired.Multiplicity.eligible 5 degrees && !Wired.Multiplicity.eligible 4 degrees &&
      !Wired.Multiplicity.eligible 5 (fun _ : Fin 4 => (0 : LinearQFT.Word 3)))
  check "a multiplicity lookup returns zero beyond the list"
    (Wired.Multiplicity.pick ((![1,3,7] : Wired.Multiplicity.ListOf 3 3),answer) 2 == (0 : LinearQFT.Word 3))

private def piChecks : IO Unit := do
  let piWords := (List.range 4).map fun i => (PiTable.compute i).out
  check "the shared table starts with the digits of pi over four" (piWords == [1,3,12,200])
  check "the first five bits of pi over four are 11001" ((List.finRange 5).map (fun i => Wired.Circle.digit (p:=3) i.val) == [true,true,false,false,true])
  check "reciprocal square root division rounds down" ((PiTable.divide 4 5 7 12).out == 2925 && (PiTable.divide 4 0 7 12).out == 0)

private def quotientChecks : IO Unit := do
  let q := Wired.Quotients.entry 3 2
  check "the reciprocal row for three has quotient 10922 and remainder two"
    (q.1.val == 10922 && q.2.val == 2)
  let a := Wired.Quotients.entry 3 0
  check "the reciprocal of one uses the extra threshold bit"
    (a.1.val == 32768 && a.2.val == 0 &&
      Wired.Quotients.check (b:=15) (a.1,32767))
  check "all 32 rows give exact Euclidean division"
    ((List.range 32).all fun j =>
      let r := Wired.Quotients.entry 5 j
      (j+1)*r.1.val + r.2.val == 2^25 && decide (r.2.val ≤ j))
  check "no remainder comparison is needed for the reciprocal of four"
    ((Wired.Quotients.entry 5 3).2.val == 0)

private def windowChecks : IO Unit := do
  let part := fun (k i : ℕ) => (List.finRange 4).map fun j =>
    Wired.Aligned.live (p:=5) (d:=2) (true,↑i,↑k,()) j
  check "ten queries use two full records and two slots in the last one"
    (part 10 0 == [true,true,true,true] && part 10 1 == part 10 0 &&
      part 10 2 == [true,true,false,false])
  check "an exact multiple of the record size leaves the final record idle"
    (part 8 2 == [false,false,false,false])
  check "an empty group has no live requests" (part 0 0 == part 8 2)
  check "the largest five bit count fits into eight four slot records"
    ((Wired.Aligned.copiesOf (p:=5) 2 31).val == 8 && part 31 7 == [true,true,true,false])

private def pairChecks : IO Unit := do
  let skippedAt := Wired.BitPairs.skipped 4 3
  check "the first omitted phase follows the retained half word"
    (skippedAt 6 && !skippedAt 5)
  check "the next input word starts a new interval"
    (!Wired.BitPairs.skipped 4 4 9 && Wired.BitPairs.skipped 4 4 10)
  check "the last bit of the first word has omitted exponent four"
    (Wired.BitPairs.exponent 3 6 == 4)

private def probeChecks : IO Unit := do
  let localTicket : Wired.BitPairs.Label 4 := (3,6,false,false)
  let farTicket : Wired.BitPairs.Label 4 := (3,7,true,false)
  let invalidTicket : Wired.BitPairs.Label 4 := (3,6,true,true)
  check "the two windows partition the cutoff without overlap"
    (Wired.BitPairs.valid 4 4 true 8 16 localTicket &&
      !Wired.BitPairs.valid 4 4 false 16 16 localTicket &&
      !Wired.BitPairs.valid 4 4 true 8 16 farTicket &&
      Wired.BitPairs.valid 4 4 false 16 16 farTicket)
  check "the fourth tag cannot supply a phase"
    (!Wired.BitPairs.valid 4 4 true 8 16 invalidTicket)
  check "input and output read opposite ends of the same pair"
    ((Wired.Probes.address true localTicket).val == 6 &&
     (Wired.Probes.address false localTicket).val == 3)
  let z : Wired.Probes.Control 3 4 := (![true,false,true],![localTicket,invalidTicket,farTicket])
  check "only the two active distances count toward the budget"
    (Wired.Probes.active z == 2 && Wired.Probes.debit z == 9)

private def assemblyChecks : IO Unit := do
  inverseChecks
  fourierChecks
  copyChecks
  stripChecks
  drawChecks
  gapChecks
  routingChecks
  wordChecks
  bankChecks
  crossingChecks
  tileChecks
  multiplicityChecks
  piChecks
  quotientChecks
  windowChecks
  pairChecks
  probeChecks

private def windowReadChecks : IO Unit := do
  let edges := (5 : LinearQFT.Word 4)
  check "the first input window reads from the most significant end"
    ((Wired.ViewBits.segment true 4 0 edges).val == 10)
  check "the last output window pads with zeros"
    ((Wired.ViewBits.segment false 4 2 edges).val == 1)
  let a : Wired.BitPairs.Label 4 := (3,6,false,false)
  let b : Wired.BitPairs.Label 4 := (3,7,true,false)
  let z := Wired.Distant.useFirst 2 (![a,b,a,b] : Wired.Probes.Tags 4 4)
  check "only the requested prefix of distant slots contributes"
    (Wired.Probes.active z == 2 && Wired.Probes.debit z == 9)

private def paymentChecks : IO Unit := do
  let runCoin := Wired.Payment.coin (p:=1)
  check "the retained three bits exclude the all-zero word"
    (!runCoin 2 2 (0,0) && runCoin 2 2 (1,1))
  check "credit is subtracted before testing the low bits"
    (runCoin 3 6 (7,8) && !runCoin 3 6 (7,4))
  check "a negative charge is rejected"
    (!runCoin 5 4 (1,0))
  check "the zero prefix can end at the last available bit"
    (runCoin 3 96 (1,0) && !runCoin 3 97 (1,0))

private def sandwichChecks : IO Unit := do
  let idle := Wired.empty (LinearQFT.Word 1 × LinearQFT.Word 1)
  let core := Wired.mix 1
  let circuit := Wired.Sandwich.runMasks (Wired.wordOrder 1) idle core idle
  let emitted := Wired.Sandwich.list circuit
  check "the tag register is used once across both passes"
    (emitted.workBits == 1 && emitted.gates.length == 3)
  check "the two tag Hadamards surround one transform on the input"
    (emitted.gates == [.H 1, .H 0, .H 1])
  check "the final tag has no support on one"
    ((List.range 2).all fun x => (List.range 2).all fun y =>
      amplitude emitted.gates (2+x) y == Exact.Coeff.zero)
  check "the input pass rejects an unset digit even at zero charge"
    (!Wired.Omitted.prefixTest (p:=1) false 0 0 (1,0) &&
     Wired.Omitted.prefixTest (p:=1) true 0 0 (1,0))

private def printerChecks : IO Unit := do
  let runPrinter (p : Wired.Printer.Prog) := p.run (fun i j => 10*i+j) (.num 4)
  let r := runPrinter (.range .input (.single (.right .input)))
  check "the address printer visits a four-wire register in order"
    (r.out.list.map (fun x => x.val) == [0,1,2,3])
  let tab := runPrinter (.op .read (.lit 3) (.lit 6))
  check "the printer reads a table entry using both coordinates" (tab.out.val == 36)
  let step : Wired.Printer.Prog := .op .add (.left (.right .input)) (.right (.right .input))
  let total := runPrinter (.loop .input (.lit 0) step)
  check "iteration keeps the preceding result and advances the index" (total.out.val == 6)
  let short := runPrinter (.op .mul (.lit 2) (.lit 2))
  let long := runPrinter (.op .mul (.lit 65536) (.lit 65536))
  check "arithmetic accounts for the operand and output lengths"
    (decide (short.cost < long.cost) && long.out.val == 4294967296)

private def pageChecks : IO Unit := do
  let preparedPage := Wired.Printer.Page.fill 32 (fun j => 3*j.val+1)
  check "the first and last table entries and the zero padding"
    (preparedPage.atIndex 0 == 1 && preparedPage.atIndex 31 == 94 &&
      preparedPage.atIndex 32 == 0 && preparedPage.atIndex 500 == 0)
  let reduced (k : ℕ) := Wired.Printer.Fraction.shrink k
  check "the product threshold repeats after its first two digits"
    ((List.range 259).all fun i => (Wired.Correction.cut 258).testBit i ==
      (Wired.Correction.cut (reduced (258-i))).testBit 0)
  check "the Fourier threshold uses the same period"
    ((List.range 260).all fun i => (Wired.Layer.cutoff 259).testBit i ==
      (Wired.Layer.cutoff (reduced (259-i))).testBit 0)

private def seedPageChecks : IO Unit := do
  let shortSeed : Calibration.Lists 2 :=
    ⟨5,1,1,[.H 0,.T 4,.CNOT 3 2 (by decide)],[.CNOT 1 0 (by decide)]⟩
  let header := Wired.Printer.header shortSeed ⟨5,9,12⟩
  let product := Wired.Printer.GatePages.fill shortSeed.product
  check "the gate and cutoff pages contain the header fields in order"
    ((List.range 8).map header.atIndex == [5,1,1,3,1,5,9,12])
  check "the gate pages distinguish H, T and CNOT and keep both wire indices"
    ((List.range 3).map product.tag.atIndex == [0,1,2] &&
      (List.range 3).map product.first.atIndex == [0,4,3] &&
      (List.range 3).map product.second.atIndex == [0,4,2])
  let powerReader : LinearQFT.BitMachine.Machine := ⟨1,0,fun _ => .stop⟩
  let portReader : Wired.Encoder.Reader := ⟨1,powerReader⟩
  check "the encoder reserves consecutive subarrays for each larger level"
    ((List.range 4).map (Wired.Encoder.extent portReader) == [2,12,52,212])

private def taggedChecks : IO Unit := do
  let residues := Wired.Pivots.Route.modulo (n:=5) (m:=2) (d:=3) (by decide) (by decide)
  check "the last slot of the shorter residue class is empty"
    (residues.find 0 2 == some 4 && residues.find 1 2 == none &&
      residues.send 3 == 1 && residues.rank 3 == 1)
  let chooseRow (i : Fin 3) := UnitaryQFT.Encoding.sendRow i (7 : Fin 8)
  check "the three tagged addresses recover their row and tag"
    ((List.finRange 3).all fun j => Wired.Pivots.tri (Fin 8) (chooseRow j) == (j,7))
  let tagged := residues.tripled
  check "the tag wraps from the third group to the first, using only the lower row"
    (tagged.send (.inr (.inr 3)) == (0,true,1) &&
      tagged.find (0,true,1) 1 == some (.inr (.inr 3)) &&
      tagged.find (0,false,1) 1 == none)

private def requestReplyChecks : IO Unit := do
  let randomTape : Wired.Gaps.Source 4 3 := (1,fun i => if i.val = 1 then 1 else 0)
  let marks := Wired.Gaps.run randomTape
  check "the scan only draws the next gap when its counter reaches zero"
    (marks.1.val == 0 && (List.finRange 4).map marks.2 == [false,true,false,true])
  let start := Wired.Drawing.single (1 : LinearQFT.Word 3) false
  let finish := Wired.Drawing.single (5 : LinearQFT.Word 3) true
  let ordered := Wired.Drawing.link start finish
  check "ordered replies retain both boundaries and the long-term flag"
    (ordered.1.val == 1 && ordered.2.1.val == 6 && !ordered.2.2.1 && ordered.2.2.2)
  check "reversed or duplicate replies are detected"
    ((Wired.Drawing.link finish start).2.2.1 && (Wired.Drawing.link start start).2.2.1)

def main : IO Unit := do
  check "one-qubit Fourier transform" ((plainData 1).accept 8 (a := 0) [.H 0])
  check "reject the identity" (! (plainData 1).accept 1 (a := 0) [])
  check "controlled Fourier transform" ((controlledData 1).accept 8 (a := 0) controlledH)
  check "reject a missing control" (! (controlledData 1).accept 2 (a := 0) [.H 1])
  let gs := Generate.trial (plainData 1) 1 1
  check "finite search" (gs == [.H 0])
  check "binary round trip" (Binary.decode 2 (Binary.write controlledH) == some controlledH)
  check "one-bit product phase" (Seed.checkDiagonal 1 (Seed.select 3 1))
  let p : Schedule.Packet 3 := .fwd [⟨0,2,1⟩]
  let result := Schedule.deliver ([.H 0,.CNOT 0 1 (by decide)] : List (Gate 2)) [p]
  check "translated addresses" (Binary.decode 3 result.1 == some [.H 1,.CNOT 1 2 (by decide)])

  let r := (Calibration.Fourier.runPlan (s := 4) (a := 0) (w := 1) fourBit 12).out
  check "Fourier calibration cuts" ((r.cuts.a,r.cuts.b,r.cuts.c) == (2817,3476,4096))
  let reduced := (List.range 8).map fun i => r.poly i - r.poly (i+8)
  check "Fourier calibration polynomial" (r.exp >= 45 &&
    reduced == expected.map (fun x => x * 2^(r.exp-45)))

  -- Cross the recursive multiplication threshold and test its upper endpoint.
  let largest := (1:ℕ) <<< (2^17)
  let odd := largest-53
  let mixed := ((1:ℕ) <<< 81293) + ((1:ℕ) <<< 723)
  check "recursive integer product" ((Fast.multiply 17 odd mixed).out == odd*mixed &&
    (Fast.multiply 17 largest largest).out == largest*largest)
  check "rounded Newton iteration" ((List.range 512).all fun n => (Fast.sqrt 4 n).out == n.sqrt)
  let near := ((1:ℕ) <<< 511) - 7
  check "square root near a square" ((Fast.sqrt 10 (near^2-1)).out == near-1 &&
    (Fast.sqrt 10 (near^2)).out == near && (Fast.sqrt 10 (near^2+1)).out == near)
  -- At s=2 the center is i. Expand 1-(1+(i+x)^3)/2 explicitly.
  let a : Calibration.Poly 2 := fun i => if i.val == 0 || i.val == 3 then 1 else 0
  let q := (Calibration.Recenter.build a 1 1).out
  let u := q.fractional
  check "shifted inverse-power coefficients"
    (q.rows 0 == ⟨2^(u+31), 2^(u+31)⟩ &&
      q.rows 1 == ⟨3*2^(u-33), 0⟩ &&
      q.rows 2 == ⟨0,-3*2^(u-97)⟩ &&
      q.rows 3 == ⟨-2^(u-161),0⟩)
  check "fourth root without roundoff" ((Calibration.Recenter.long 2 1).out == ⟨0,0⟩)

  check "controlled H expansion" (Listing.Control.ch (n:=2) 0 1 (by decide) == controlledH)
  let s := (LinearQFT.Uniform.partition 1 1 (by decide) (by decide)).2
  let one := Listing.emit (b:=1) (w:=0) pairQft s
  check "padded one-bit transform" ((plainData 1).accept 4 (a:=2) one)
  let t := (LinearQFT.Uniform.partition 1 2 (by decide) (by decide)).2
  check "exact two-bit transform" ((plainData 2).accept 4 (a:=2)
    (Listing.emit (b:=1) (w:=0) pairQft t))
  let layout := (LinearQFT.Uniform.partition 2 7 (by decide) (by decide)).2
  let out := Listing.produce layout ⟨1,fourBit⟩
  check "overlapping scan with two inverse calls and a short final block"
    (out.plain == Listing.layout (b:=2) (w:=1) fourBit layout ++ Listing.reversal 7 5)
  check "encoding both output streams"
    (Binary.readStream _ out.streams.1 == some out.plain &&
     Binary.readStream _ out.streams.2 == some out.controlled)

  -- Compare the linear division pass with direct integer division.
  check "reciprocal bits, including the empty register" ([0,1,2,7,23,53,128,1024,8192].all
    fun k =>
      let a := Amplifier.thresholdBits k
      let v := Amplifier.numer * 2^k / Amplifier.denom
      a.size == k && (List.range k).all fun i => a[i]? == some (v.testBit i))
  let z := fun _ : Fin 1 => false
  let pos := Amplifier.reflectList 0 0 true
  let neg := Amplifier.reflectList 0 0 false
  check "both reflection signs on an empty workspace"
    (Seed.eval pos z z == Exact.Coeff.one.scale pos.length &&
     Seed.eval neg z z == Exact.Coeff.one.neg.scale neg.length)
  let r := Amplifier.finish (P:=2) ⟨0,pairQft⟩
  check "calibration and amplification on two data wires"
    (r.workBits == 11 && r.gates.length > pairQft.length &&
     Binary.readStream _ (Binary.write r.gates) == some r.gates)

  check "enumeration includes both permutations on two vertices"
    (((Graph.Program.perm 2).any fun e => e 0 == 1) &&
     ((Graph.Program.perm 2).any fun e => e 1 == 1))
  let smallGraph := Graph.Program.graph 2 1 1 1
  check "explicit graph matches finite minimum"
    (Graph.key smallGraph == Graph.key (Graph.choose 2 1 1 1))
  let ports := Graph.Program.select 2 1 1 1
  check "explicit port test agrees with full check"
    ((Graph.Program.probes 2 1 1).all (Graph.Program.probe 1 ports) ==
     Graph.checkTable 2 1 ports)
  check "dimension search at a large seed width"
    (Graph.Program.fitsSize (2^128) 1 (Graph.Program.params (2^128) 1))

  check "trace threshold at equality and one unit below"
    (Bootstrap.enough ⟨255,7⟩ 8 9 && !(Bootstrap.enough ⟨254,0⟩ 8 9))
  check "approximate four-wire list fails exponential accuracy test"
    (!(Bootstrap.probe 4 1 fourBit).out && !(Bootstrap.passes 4 1 fourBit))
  check "search over three wires includes all one-gate lists"
    ((Search.enumerate 3 1).length == 13 && (Search.enumerate 3 2).length == 157)

  let w := Wired.literal (A:=LinearQFT.Word 2) (n:=2) (a:=0) (Equiv.refl _) pairQft
  let xy := Wired.seq w (Wired.adj w)
  check "numbered gates on the same pair of wires"
    (Wired.compile xy (Equiv.refl _) == pairQft ++ Binary.backwards pairQft)
  let ctrl := Wired.conditional (n:=2) (Equiv.refl _) w
  check "control includes the entire physical list"
    (Wired.compile ctrl (Wired.flagOrder (A:=LinearQFT.Word 2) (n:=2) (Equiv.refl _)) ==
     Listing.Control.withControl (n:=2) (w:=0) pairQft)
  let half := Wired.literal (A:=LinearQFT.Word 0) (n:=0) (a:=2)
    (Equiv.refl _) [.H 0,.H 1]
  let wave := Wired.amplifyList (n:=0) (Equiv.refl _) half
  let allGates := Wired.compile wave (n:=0) (Equiv.refl _)
  check "amplification includes the full workspace"
    (allGates == Amplifier.regroup 0 2 3 (Amplifier.triple 0 2 [.H 0,.H 1]))

  let gates := Wired.compile (Wired.add 2) (Wired.bothOrder 2)
  check "all 16 inputs to addition including overflow, with the carry returned to zero"
    (gates.length == 156 && (List.range 16).all fun i =>
      amplitude gates (i%4 + 4*((i%4+i/4)%4)) i == Exact.Coeff.one.scale gates.length)
  check "amplification sends the half amplitude to one"
    (amplitude allGates 0 0 == Exact.Coeff.one.scale allGates.length)
  let seed := Wired.compile (Wired.raw 1 pairQft) (Wired.bothOrder 1)
  check "copying the two operands selects the simulated diagonal"
    ((List.range 4).all fun i =>
      let data : Fin 2 → Bool := fun j => i.testBit j
      amplitude seed i i == (Seed.eval pairQft data data).scale (seed.length-pairQft.length))
  let sign := Wired.compile (Wired.nzSign 2) (Wired.wordOrder 2)
  check "zero is the only positive amplitude of the nonzero sign"
    ((List.range 4).all fun i =>
      amplitude sign i i == (if i == 0 then Exact.Coeff.one else Exact.Coeff.one.neg).scale sign.length)

  let localPhase := Wired.literal (a:=0) (Wired.bothOrder 1) (List.replicate 4 (.T 0))
  let two := Wired.layer (Equiv.refl (Fin 2)) localPhase
  let ix : Fin 2 × Fin 1 ≃ Fin 2 := finProdFinEquiv
  let dataOrder := (Equiv.sumCongr ix ix).trans finSumFinEquiv
  let both := Wired.compile two dataOrder
  check "two disjoint workspaces and two independent signs in a phase batch"
    (two.aux == 4 && [0,1,2,3,7,10,12,13].all fun i =>
      amplitude both i i == (if (i.testBit 0 ^^ i.testBit 1) then Exact.Coeff.one.neg
                              else Exact.Coeff.one).scale both.length)
  let zero := Wired.layer (Equiv.refl (Fin 0)) localPhase
  let ix0 : Fin 0 × Fin 1 ≃ Fin 0 := finProdFinEquiv
  check "a batch with no pairs prints no gates"
    ((Wired.compile zero ((Equiv.sumCongr ix0 ix0).trans finSumFinEquiv)).isEmpty &&
      zero.aux == 0)

  let oneIndex := Wired.Index.fin 1
  let sumPlan := Wired.arrayPlus 1 oneIndex
  let entry := oneIndex.bits 1
  let inputs := Wired.joinOrder entry entry
  let order := Wired.joinOrder (Wired.joinOrder inputs entry) (Wired.wordOrder sumPlan.extra)
  let sumList := Wired.compile sumPlan.code order
  check "two terms added to one destination, with both work registers cleared"
    (sumPlan.code.aux == 4 && (List.range 4).all fun i =>
      amplitude sumList (i+4*((i%2+i/2)%2)) i == Exact.Coeff.one.scale sumList.length)
  let net := Wired.Net.inject (Wired.Index.fin 1) (Fin.castAddEmb 1)
  let fromTwo := net.back 1
  let twoOrder := (Wired.Index.fin 2).bits 1
  let outOrder := Wired.joinOrder (Wired.joinOrder twoOrder entry) (Wired.wordOrder fromTwo.extra)
  let backList := Wired.compile fromTwo.code outOrder
  check "transpose of zero padding selects the intended wire"
    ((List.range 4).all fun i =>
      amplitude backList (i+4*(i%2)) i == Exact.Coeff.one.scale backList.length)

  let table : LinearQFT.BitMachine.Machine := ⟨1,0,fun _ => .stop⟩
  let reader : Wired.Encoder.Reader := ⟨1,table⟩
  check "the encoder chooses the smallest level that fits, including at a boundary"
    ([2,3,8,9].map (Wired.Encoder.index reader) == [0,1,1,2])
  check "one stored destination per incident edge on a test machine"
    ((Wired.Encoder.neighbor reader 0 ⟨0,Wired.Encoder.width_pos ..⟩ 0).val == 0 &&
      Wired.Encoder.visits reader 2 == (8+32)*1024)

  let m := Wired.Arguments.retain oneIndex 2
  let pairOrder := Wired.joinOrder (Wired.Arguments.switches oneIndex) (oneIndex.bits 2)
  let maskOrder := Wired.joinOrder (Wired.joinOrder pairOrder (oneIndex.bits 2))
    (Wired.wordOrder m.extra)
  let masked := Wired.compile m.code maskOrder
  check "one mask bit controls both bits of a word"
    (masked.length == 74 && (List.range 8).all fun i =>
      amplitude masked (i+8*(if i%2 == 1 then i/2 else 0)) i == Exact.Coeff.one.scale masked.length)
  let pad := Wired.copy (Wired.wordOrder 3) (A := LinearQFT.Word 2)
    (B := LinearQFT.Word 3) (Wired.Arguments.padWire 2 3)
  let padded := Wired.compile pad (Wired.joinOrder (Wired.wordOrder 2) (Wired.wordOrder 3))
  check "an aligned two-bit word leaves the low bit zero"
    ((List.range 4).all fun i => amplitude padded (i+4*(2*i)) i == Exact.Coeff.one.scale padded.length)

  let parityPlan := Wired.BitPlans.Code.xorGate.plan
  let parityOrder := Wired.joinOrder
    (Wired.joinOrder Wired.BitPlans.Code.bitsTwo Wired.boolOrder) (Wired.wordOrder parityPlan.extra)
  let parity := Wired.compile parityPlan.code parityOrder
  check "the parity of two bits is written to a fresh register"
    (parity.length == 2 && (List.range 4).all fun i =>
      amplitude parity (i+4*((i%2+i/2)%2)) i == Exact.Coeff.one.scale parity.length)
  let always := (Wired.BitPlans.Code.ltConst 1 2).plan
  let flag := Wired.compile always.code (Wired.joinOrder
    (Wired.joinOrder (Wired.wordOrder 1) Wired.boolOrder) (Wired.wordOrder always.extra))
  check "the threshold just beyond the largest representable value accepts every input"
    ((List.range 2).all fun i =>
      amplitude flag (i+2) i == Exact.Coeff.one.scale flag.length)

  let p := Wired.Pivots.Route.modulo (n:=5) (m:=2) (d:=3) (by decide) (by decide)
  check "the last residue has no third slot" (p.find 0 2 == some 4 && p.find 1 2 == none)
  let x : Fin 5 → Bool := fun i => decide (i.val ≥ 1)
  check "only the first active bit in each row is selected"
    (((List.finRange 5).map (p.first x)) == [false,true,true,false,false])

  let flags := Wired.compile Wired.Payloads.check Wired.BitPlans.Code.bitsTwo
  check "the rejection bit clears both possible signs from the clean block"
    (amplitude flags 1 1 == Exact.Coeff.zero && amplitude flags 3 3 == Exact.Coeff.zero)
  check "the accepted terms have opposite signs"
    (amplitude flags 0 0 == Exact.Coeff.one.scale flags.length &&
      amplitude flags 2 2 == (Exact.Coeff.one.scale flags.length).neg)

  let qFlag := Wired.compile Wired.Series.readFlag Wired.Series.flagOrder
  let imag := (Exact.Coeff.T.times Exact.Coeff.T).scale (qFlag.length-2)
  check "the two low bits of the degree select i and minus i"
    (amplitude qFlag 4 4 == imag && amplitude qFlag 6 6 == imag.neg)
  check "a rejected imaginary term contributes zero"
    (amplitude qFlag 5 5 == Exact.Coeff.zero)
  let scalar := Wired.compile (Wired.Inner.attenuate Bool 2 3) Wired.boolOrder
  check "three positive signs out of four give amplitude one half"
    (amplitude scalar 0 0 == Exact.Coeff.one.scale (scalar.length-1))
  check "the first piece omits exactly the bottom two bits of the second word"
    (Wired.Inner.omits 6 2 0 1 && !Wired.Inner.omits 6 2 1 2 && !Wired.Inner.omits 6 2 2 0)
  check "the last window shifts the second operand left by two places"
    (Wired.Inner.leftShift 6 2 2 == 2 && Wired.Inner.lowCount 6 2 2 == 0)

  check "the leading-zero condition splits at a subword boundary"
    (Wired.Small.initial 8 24 11 == 0 && Wired.Small.initial 8 16 11 == 3 &&
      Wired.Small.initial 8 8 11 == 8)
  check "the degree cycles through all four powers of i"
    ((List.range 8).all fun k =>
      Wired.Small.turnFlags ((true,true),k.testBit 0,k.testBit 1) == Wired.Series.flag true (k+1))
  check "a rejected term is ignored in the constant half of the sample"
    (Wired.Small.turnFlags ((false,false),true,true) == Wired.Series.flag true 0)

  let phasePair (a b : Fin 7) (h : a ≠ b) : List (Gate 7) :=
    [.T a,.T b] ++ Listing.Control.xorT a b h
  let signPair (a b : Fin 7) (h : a ≠ b) := phasePair a b h ++ phasePair a b h
  let carry : List (Gate 7) := [.H 6] ++
    Listing.Control.ccz 0 3 6 (by decide) (by decide) (by decide) ++ [.H 6]
  let high := phasePair 0 4 (by decide) ++ phasePair 1 3 (by decide) ++
    signPair 2 3 (by decide) ++ signPair 1 4 (by decide) ++ signPair 0 5 (by decide)
  let exactProduct := carry ++ [.T 6] ++ carry ++ high
  check "the trace test accepts an exact three-bit product phase"
    (Wired.SeedMaker.probe 3 exactProduct).out
  check "the trace test rejects omission of the lowest product bit"
    (!(Wired.SeedMaker.probe 3 high).out)
  check "the first valid circuit is selected after a failed trial"
    ((([⟨7,high⟩,⟨7,exactProduct⟩] : List Bootstrap.ProductList).find?
      (Wired.SeedMaker.check 3)).map (fun X => X.gates.length) == some exactProduct.length)

  let edges : Wired.Compact.Ports 4 3 2 :=
    fun i j => if i = 0 then (if j = 0 then 2 else 1)
      else if i = 1 then (if j = 0 then 1 else 0) else 0
  let flags : Wired.Compact.Marks 4 := fun i => i != 3
  let data : Wired.Compact.Words 4 4 := fun i => i.val + 5
  let route := Wired.Compact.paths edges 3 flags
  let result := Wired.Compact.move edges 3 (flags,data)
  check "the last sender must wait for the other two to move"
    (!Wired.Compact.paths edges 2 flags (2,0) && route (2,0))
  check "only the three marked records reach the outputs in reverse order"
    ((List.finRange 3).all result.1 &&
      result.2 0 == 7 && result.2 1 == 6 && result.2 2 == 5)
  let replies : Wired.Compact.Words 3 4 := fun i => i.val + 1
  let received := Wired.Compact.back edges route replies
  check "each marked record retrieves its reply through the same route"
    (received 0 == 3 && received 1 == 2 && received 2 == 1 && received 3 == 0)

  let rows : Wired.Order.Rows 1 2 Bool := ![(2,false,true)]
  let addresses : Fin 3 → LinearQFT.Word 2 := ![2,0,2]
  let answers := addressAnswers 1 3 2 2 (by decide) (rows,addresses)
  check "the lookup restores repeated requests in order and returns zero for a missing key"
    ((List.finRange 3).map answers == [true,false,true])
  let h := Wired.Order.hits addresses
  check "repeated addresses mark a single table row"
    ((List.finRange 4).map h == [true,false,true,false])

  tableChecks
  assemblyChecks
  windowReadChecks
  paymentChecks
  sandwichChecks
  printerChecks

  let testTable : LinearQFT.BitMachine.Machine := ⟨1,0,fun _ => .stop⟩
  let testReader : Wired.Encoder.Reader := ⟨1,testTable⟩
  let bank := Wired.Printer.withGraph testReader (fun i j => i*64+j)
  check "the graph reader and the numerical table use disjoint addresses"
    (bank 16 (1024*7+1023) == (Wired.Encoder.neighbor testReader 0
      ⟨7,by change 7 < 8;decide⟩ 1023).val && bank 17 2 == 514)
  pageChecks
  seedPageChecks
  taggedChecks
  requestReplyChecks
