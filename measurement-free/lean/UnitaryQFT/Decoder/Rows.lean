import UnitaryQFT.Subword.Recovery

/-!
Each output of an XOR-linear map is the parity of a subset of the
input bits. Its expression as a row allows us to lift it to word
addition. This representation does not count shared gates.
-/

namespace UnitaryQFT.Voting
open LinearQFT Subword Finset

theorem as_rows {k : ℕ} {Y : Type} (enc : Bits k → Y → Bool)
    (h : ∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) :
    ∃ R : Y → Row k, enc = encodeRows R := by
  let z : Bits k := fun _ => false
  have hz (j : Y) : enc z j = false := by simpa [z] using h z z j
  let restrict := fun (S : Finset (Fin k)) (x : Bits k) (i : Fin k) =>
    if i ∈ S then x i else false
  have single (j : Y) (i : Fin k) :
      ∃ r : Row k, ∀ x, enc (restrict {i} x) j = r.encode x := by
    let b : Bits k := fun u => decide (u = i)
    refine ⟨if enc b j then .input i else .zero,fun x => ?_⟩
    cases he : x i with
    | false =>
      have heq : restrict {i} x = z := by
        funext u
        by_cases hu : u = i <;> simp [restrict,z,hu,he]
      rw [heq,hz]
      split <;> simp [Row.encode,he]
    | true =>
      have heq : restrict {i} x = b := by
        funext u
        by_cases hu : u = i <;> simp [restrict,b,hu,he]
      rw [heq]
      split <;> simp_all only [Row.encode]
  have aux (S : Finset (Fin k)) (j : Y) :
      ∃ r : Row k, ∀ x, enc (restrict S x) j = r.encode x := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨.zero,fun x => ?_⟩
      simpa [restrict,z,Row.encode] using hz j
    | @insert i S hi ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨s,hs⟩ := single j i
      refine ⟨.add s r,fun x => ?_⟩
      have heq : restrict (insert i S) x = fun u => restrict {i} x u ^^ restrict S x u := by
        funext u
        by_cases hu : u = i <;> simp [restrict,hu,hi]
      rw [heq,h,hs,hr,Row.encode]
  choose R hR using aux univ
  refine ⟨R,?_⟩
  funext x j
  simpa [restrict,encodeRows] using hR j x

end UnitaryQFT.Voting
