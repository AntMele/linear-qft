import UnitaryQFT.Decoder.Protect
import UnitaryQFT.Decoder.Transport
import UnitaryQFT.Encoding.GroupBitsLogic

/-!
The encoder computes the checks independently in each group and
then invokes the recursive encoder once. Its systematic coordinates
are the original message bits, available by projection.
-/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Encoding Protection

variable {I R Y : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype Y] [DecidableEq Y] {k g : ℕ}

theorem side_cost (H : Checks k I R) {b : ℕ}
    (hh : Computes (fun x => indicator (H.enc (support x))) b) :
    Computes (fun x : Fin g × I → Bool => indicator (side H (support x))) (g*b) := by
  let split := fun (x : Fin g × I → Bool) (j : Fin g) (i : I) => x (j,i)
  let checks := fun (x : Fin g × I → Bool) (j : Fin g) => indicator (H.enc (support (split x j)))
  have hp (j : Fin g) : Projection (fun x => split x j) :=
    fun p => .inr ⟨((j,p.1),p.2),fun _ => rfl⟩
  have hc := Computes.assemble (f:=checks) (fun j => hh.pre (hp j))
  rw [Fintype.card_fin] at hc
  have join : Projection (fun z : Fin g → R → Bool => fun p : Fin g × R => z p.1 p.2) :=
    fun p => .inr ⟨(p.1.1,p.1.2,p.2),fun _ => rfl⟩
  convert hc.map join using 1
  funext x p
  have he : row (support x) p.1 = support (split x p.1) := by
    ext i
    simp [row,support,split]
  simp [checks,indicator,side,joinRows,he]

theorem fast_protect (H : Checks k I R) (C : Code k (Fin g × R) Y) {b c : ℕ}
    (hh : Computes (fun x => indicator (H.enc (support x))) b)
    (hc : Computes (fun x => indicator (C.enc (support x))) c) :
    Computes (fun x => indicator ((protectedCode H C).enc (support x))) (g*b+c) := by
  have hr := (side_cost (g:=g) H hh).seq hc
  have hp := (Computes.proj (Projection.self (Fin g × I → Bool))).pair hr
  have join : Projection (fun z : (Fin g × I → Bool) × (Y → Bool) => Sum.elim z.1 z.2) := by
    rintro ⟨i|j,p⟩
    · exact .inr ⟨Sum.inl (i,p),fun _ => rfl⟩
    · exact .inr ⟨Sum.inr (j,p),fun _ => rfl⟩
  rw [Nat.zero_add] at hp
  convert hp.map join using 1
  funext x j
  change indicator (enc H C (support x)) j = _
  rw [support_indicator]
  cases j <;> simp [enc,indicator,support]

end UnitaryQFT.Voting
