import UnitaryQFT.Printer.Ports

/-! Cost of printing the flags, including every routing round. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Compact BitPlans
variable {S T U : Frame} {r : T → S} {m n d b k w : S → ℕ}
    {a : ∀ i, Ports (m i) (n i) (d i)}
    {R : S → ℝ} {j : ∀ i, Fin (m i)} {x : ∀ i, Fin (d i)}
namespace Access

theorem job (q : Access S a) (v : FastNat S b) (h : ∀ i, Valid (a i) (b i) (R i)) :
    Codes S (fun i => jobCode (a i) (b i) (h i)) := by
  let L := (Indexing.fin q.left).flags
  let H := (Indexing.fin q.right).flags
  have E := (q.degree.mul (.const S 34200)).add (.const S 34200)
  unfold jobCode
  apply Codes.same
  apply Codes.thenDo _ _ (L.join H q.left) (q.left.add q.right)
  · apply Codes.both _ (q.free v h)
    unfold Codes Code.read
    apply Plans.fromRead L q.left
    exact ⟨fun _ _ t => t.inr _⟩
  · apply Codes.both
    · apply Codes.vector q.index E
      intro T r l j hj
      exact (q.pull l).test hj.fst hj.snd
    · apply Codes.vector (Indexing.fin q.left) E
      intro T r l j hj
      exact (q.pull l).pending hj

theorem union (fm : FastNat S m) (fd : FastNat S d) :
    Codes S (fun i => Compact.unite (m i) (d i)) := by
  unfold Compact.unite
  apply Codes.vector ((Indexing.fin fm).prod (Indexing.fin fd)) (FastNat.const S 6 |>.add (.const S 6) |>.add (.const S 99))
  intro T r l j hj
  apply Codes.disj
  · exact Codes.wire ((hj.pair (Fast.trivial T)).inl _)
  · exact Codes.wire ((hj.pair (Fast.trivial T)).inr _)

theorem load (fd : FastNat S d) (fb : FastNat S b) : FastNat S (fun i => loadCost (d i) (b i)) :=
  ((fd.mul (((FastNat.const S 133).mul fb).succ)).add fb).add
    (((FastNat.const S 9).mul (((FastNat.const S 7).mul fb).add
      ((FastNat.const S 68100).mul fb.succ))).add (.const S 7))

theorem fee (fd : FastNat S d) (fb : FastNat S b) : FastNat S (fun i => Compact.price (d i) (b i)) := by
  have tp := ((FastNat.const S 9).mul ((fd.mul (.const S 34200)).add (.const S 34200))).add (.const S 7)
  exact ((((FastNat.const S 2040).add (load fd fb)).add (fd.succ.mul tp)).add
    ((FastNat.const S 2050).mul fd))

theorem route (q : Access S a) (v : FastNat S b) (h : ∀ i, Valid (a i) (b i) (R i))
    (fk : FastNat S k) (tk : Tiny S k) :
    Codes S (fun i => routing (a i) (b i) (h i) (k i)) := by
  have G := (q.left.mul (fee q.degree v)).mul fk.succ
  let L := (Indexing.fin q.left).flags
  let H := q.index.flags
  have W := q.left.mul q.degree
  apply Codes.iterate (z:=fun i j => routing (a i) (b i) (h i) j)
    (u:=fun i _ => Code.flags (Index.fin (m i))) (v:=fun i _ => Code.flags (edgeOrder (m i) (d i)))
    fk tk G.bits (fun _ _ hj => Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)) (Budget.id S _)
  · intro T r l j fj hj
    exact ⟨q.left.pull l,L.pull l,W.pull l,H.pull l⟩
  · simp only [routing]
    apply Codes.weaken
    unfold Codes Code.read
    apply Plans.fromRead H W
    exact ⟨fun _ _ _ => (Fast.constant _ false).inl _⟩
  · intro T r l j fj hj prev
    simp only [routing]
    apply Codes.weaken
    apply Codes.same
    apply Codes.thenDo ((q.job v h).pull l) _ ((H.join L W).pull l) ((W.add q.left).pull l)
    apply Codes.thenDo _ (union (q.left.pull l) (q.degree.pull l)) ((H.join H W).pull l) ((W.add W).pull l)
    apply Codes.both
    · unfold Codes Code.read
      apply Plans.fromRead (H.pull l) (W.pull l)
      exact ⟨fun _ _ t => (t.inl _).inr _⟩
    · apply Codes.pre prev _ (L.pull l) (q.left.pull l)
      exact ⟨fun _ _ t => (t.inr _).inr _⟩
end Access

end UnitaryQFT.Preprocessing.Wired.Printer
