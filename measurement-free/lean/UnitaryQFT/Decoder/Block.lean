import UnitaryQFT.Decoder.Concrete

/-! A group code at the rate in Appendix F. With correct checks, the
failure event is common to all messages. Gate counts for implementing
the decoder are separate from this statement. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Decoder Finset
open scoped symmDiff Classical

variable {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ}

abbrev Location := Unit ⊕ Fin 8

def pack (z : Partitions.Check 1) : Location → ZMod 2 := Sum.elim (fun _ => z.1) z.2
def unpack (y : Location → ZMod 2) : Partitions.Check 1 :=
  (y (.inl ()),fun j => y (.inr j))

theorem pack_add (x y : Partitions.Check 1) : pack (x+y) = pack x + pack y := by
  funext i
  cases i <;> rfl

theorem group_code (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R)
      (enc : Finset I → R → ZMod 2) (dec : (R → ZMod 2) → Finset I → Finset I),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      (∀ X E, enc (X ∆ E) = enc X + enc E) ∧
      ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (fun e => ∃ X, dec (enc X) (X ∆ support e) ≠ X) ≤
          (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  letI : Fintype ColorField := Fintype.ofFinite _
  obtain ⟨Q,m,⟨D⟩,sep,hb⟩ := concrete t
  let R := Location × Q.Rows
  let enc := fun (X : Finset (Position t)) (r : R) => pack (Q.compact X r.2) r.1
  let read := fun (y : R → ZMod 2) => Q.read (fun r => unpack (fun i => y (i,r)))
  let dec := fun y Y => Q.decode (D.merge (read y)) Y t
  refine ⟨Position t,R,inferInstance,inferInstance,inferInstance,enc,dec,
    position_count _,?_,?_,?_⟩
  · have hc : Fintype.card Location = 9 := by simp [Location]
    rw [Fintype.card_prod,hc]
    exact Q.row_count (hb 1 ht)
  · intro X E
    funext r
    simp only [enc,Q.compact_xor,Pi.add_apply,pack_add]
  · intro P hp
    exact Partitions.first_failure D sep P hp hk hkt

end UnitaryQFT.Voting
