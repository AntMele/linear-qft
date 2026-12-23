import UnitaryQFT.Classical.Emit

/-!
# A binary gate list that carries its wire count

The payload uses the existing two-bit tags and two little-endian wire
addresses per instruction. Its decoder requires the number of wires.
We include a header to recover this number even for an empty list.
One complete stream describes one circuit.
-/

namespace HexagonV2.Printing
open UnitaryQFT.Preprocessing

variable {w n m a b c N t : ℕ}

/-- Width zero has no highest wire. In all other cases this is the
unpadded binary address of the highest wire, least significant bit first. -/
def highest : ℕ → Option (List Bool)
  | 0 => none
  | i+1 => some i.bits

/-- Each address bit has a leading one. A zero ends the address. -/
def mark : List Bool → List Bool
  | [] => [false]
  | x :: xs => true :: x :: mark xs

def header (w : ℕ) : List Bool :=
  match highest w with
  | none => [false]
  | some xs => true :: mark xs

def encode (gs : List (Gate w)) := header w ++ Binary.write gs

def unmark : List Bool → Option (ℕ × List Bool)
  | false :: ys => some (0,ys)
  | true :: x :: ys => (unmark ys).map fun (i,zs) => (Nat.bit x i,zs)
  | _ => none

def readHeader : List Bool → Option (ℕ × List Bool)
  | false :: ys => some (0,ys)
  | true :: ys => (unmark ys).map fun (i,zs) => (i+1,zs)
  | _ => none

abbrev Program := Σ w : ℕ, List (Gate w)

/-- The receiver needs no wire count or list length. -/
def decode (bits : List Bool) : Option Program := do
  let (w,ys) ← readHeader bits
  let gs ← Binary.decode w ys
  return ⟨w,gs⟩

private theorem read_address (xs ys : List Bool) :
    unmark (mark xs ++ ys) = some (xs.foldr Nat.bit 0,ys) := by
  induction xs <;> simp [unmark,mark, *]

private theorem read_bits (i : ℕ) : i.bits.foldr Nat.bit 0 = i := by
  suffices h : ∀ xs : List Bool, ∀ k : ℕ, k.bits = xs → xs.foldr Nat.bit 0 = k from h _ i rfl
  intro xs
  induction xs with
  | nil =>
    intro k hk
    have hl := Nat.size_eq_bits_len k
    rw [hk,List.length_nil] at hl
    have hm := Nat.size_le.mp hl.ge
    simpa using (show 0 = k by omega)
  | cons b xs ih =>
    intro k hk
    have hb : k.bodd = b := by rw [Nat.bodd_eq_bits_head,hk]; rfl
    have ht : k.div2.bits = xs := by rw [Nat.div2_bits_eq_tail,hk]; rfl
    rw [List.foldr_cons,ih _ ht,← hb,Nat.bit_bodd_div2]

theorem read_header (w : ℕ) (xs : List Bool) :
    readHeader (header w ++ xs) = some (w,xs) := by
  cases w <;> simp [header,highest,readHeader,read_address,read_bits]

@[simp] theorem roundtrip (gs : List (Gate w)) :
    decode (encode gs) = some ⟨w,gs⟩ := by
  simp [decode,encode,read_header]

theorem injective : Function.Injective (fun p : Program => encode p.2) := by
  rintro ⟨w,gs⟩ ⟨v,hs⟩ he
  have hh := congrArg decode he
  simpa only [roundtrip,Option.some.injEq] using hh

theorem mark_length (xs : List Bool) : (mark xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [mark,List.length_cons,ih]; omega

/-- A positive width is determined by the address of the last wire. -/
theorem digits_succ (i : ℕ) : digits (i+1) = i.bits.length+1 := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · rw [digits,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ]
    have := Nat.lt_size_self i
    omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (digits_pos (Nat.succ_pos i))
    rw [add_comm] at hd
    rw [hd,Nat.add_le_add_iff_right,Nat.size_le]
    have hh : 2*(i+1) ≤ 2^digits (i+1) := Nat.le_pow_clog (by decide) _
    rw [hd,pow_succ] at hh
    omega

theorem header_length (w : ℕ) :
    (header w).length = if w = 0 then 1 else 2*digits w := by
  cases w with
  | zero => rfl
  | succ i =>
    simp only [header,highest,List.length_cons,mark_length,Nat.succ_ne_zero,if_false,digits_succ]
    omega

theorem encode_length (gs : List (Gate w)) :
    (encode gs).length = (if w = 0 then 1 else 2*digits w) + gs.length*(2+2*digits w) := by
  rw [encode,List.length_append,header_length,Binary.size]

end HexagonV2.Printing
