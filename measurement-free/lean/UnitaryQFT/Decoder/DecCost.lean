import UnitaryQFT.Decoder.ProtectCost

/-!
The recursive decoder recovers the checks once. We then pass each
row of recovered checks to its group decoder together with the received
message bits in that group. Shortening selects the requested outputs.
-/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Encoding Protection

variable {I J R Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] {k g : ℕ}

theorem decode_shorten {k : ℕ} (a : I ↪ J) (C : Code k J Y) {c : ℕ}
    (hc : Computes (fun x => indicator (C.dec (support x))) c) :
    Computes (fun x => indicator ((C.shorten a).dec (support x))) c := by
  have hp : Projection (fun z : J → Bool => fun i => z (a i)) :=
    fun p => .inr ⟨(a p.1,p.2),fun _ => rfl⟩
  convert hc.map hp using 1
  funext x i
  simp [Code.shorten,indicator]

private theorem decode_groups (H : Checks k I R) {b : ℕ}
    (hh : Computes (fun x : (R → Bool) × (I → Bool) =>
      indicator (H.dec (support x.1) (support x.2))) b) :
    Computes (fun x : (Fin g × R → Bool) × (Fin g × I → Bool) =>
      indicator (joinRows fun j => H.dec (row (support x.1) j) (row (support x.2) j))) (g*b) := by
  let split := fun (x : (Fin g × R → Bool) × (Fin g × I → Bool)) (j : Fin g) =>
    (fun r => x.1 (j,r), fun i => x.2 (j,i))
  let decode := fun (x : (Fin g × R → Bool) × (Fin g × I → Bool)) (j : Fin g) =>
    indicator (H.dec (support (split x j).1) (support (split x j).2))
  have hs (j : Fin g) : Projection (fun x => split x j) := by
    rintro (p|p)
    · exact .inr ⟨Sum.inl ((j,p.1),p.2),fun _ => rfl⟩
    · exact .inr ⟨Sum.inr ((j,p.1),p.2),fun _ => rfl⟩
  have hc := Computes.assemble (f:=decode) (fun j => hh.pre (hs j))
  rw [Fintype.card_fin] at hc
  have join : Projection (fun z : Fin g → I → Bool => fun p : Fin g × I => z p.1 p.2) :=
    fun p => .inr ⟨(p.1.1,p.1.2,p.2),fun _ => rfl⟩
  convert hc.map join using 1
  funext x p
  simp [decode,indicator,joinRows,row,support,split]

theorem decode_protect (H : Checks k I R) (C : Code k (Fin g × R) Y) {b c : ℕ}
    (hh : Computes (fun x : (R → Bool) × (I → Bool) =>
      indicator (H.dec (support x.1) (support x.2))) b)
    (hc : Computes (fun x => indicator (C.dec (support x))) c) :
    Computes (fun x => indicator ((protectedCode H C).dec (support x))) (g*b+c) := by
  have hchecks : Projection (fun x : ((Fin g × I) ⊕ Y) → Bool => fun y => x (.inr y)) :=
    fun p => .inr ⟨(Sum.inr p.1,p.2),fun _ => rfl⟩
  have hdata : Projection (fun x : ((Fin g × I) ⊕ Y) → Bool => fun y => x (.inl y)) :=
    fun p => .inr ⟨(Sum.inl p.1,p.2),fun _ => rfl⟩
  have h := ((hc.pre hchecks).pair (Computes.proj hdata)).seq (decode_groups H hh)
  rw [Nat.add_zero,Nat.add_comm] at h
  convert h using 1
  funext x
  change indicator (dec H C (support x)) = _
  rw [support_indicator]
  simp [dec,row,support]

end UnitaryQFT.Voting
