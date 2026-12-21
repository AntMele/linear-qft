import UnitaryQFT.Classical.Translate
import UnitaryQFT.Classical.Relocate
import UnitaryQFT.Classical.Emit

/-! Translate and serialize one H, T or CNOT instruction. Only unpadded
binary wire indices and interval descriptors are supplied. As in Emit,
the common output width is a reusable strip of digits N marks. The bit
cost includes padding all addresses, even if the same intervals are
used again for the next gate. -/
namespace UnitaryQFT.Preprocessing.Translate

variable {n N : ℕ}

/-- The interval list implements the specified embedding on every
wire. The order of the list determines priority when intervals overlap. -/
def Maps (e : Fin n ↪ Fin N) (L : Layout) : Prop :=
  Fits (digits N) L ∧ ∀ i, index i.val L = (e i).val

def pad : Emit.Strip → Bits → Bits × ℕ
  | [], _ => ([],1)
  | _::ds, xs =>
    let r := pad ds xs.tail
    (xs.headI :: r.1,r.2+1)

theorem pad_steps (clock : Emit.Strip) (xs : Bits) : (pad clock xs).2 = clock.length+1 := by
  induction clock generalizing xs with
  | nil => rfl
  | cons _ ds ih => simp only [pad,ih,List.length_cons]

theorem pad_word (d x : ℕ) : (pad (List.replicate d ()) x.bits).1 = word d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,pad,←Nat.div2_bits_eq_tail,Nat.div2_val,
      ←Nat.bodd_eq_bits_head,ih]
    simp only [word,Binary.put,Nat.mod_two_of_bodd]
    cases x.bodd <;> rfl

def raw (u : Segment ℕ) : Segment Bits := ⟨u.start.bits,u.stop.bits,u.dest.bits⟩

def prepare (clock : Emit.Strip) : List (Segment Bits) → List (Segment Bits) × ℕ
  | [] => ([],1)
  | u::L =>
    let s := pad clock u.start
    let t := pad clock u.stop
    let z := pad clock u.dest
    let rest := prepare clock L
    (⟨s.1,t.1,z.1⟩ :: rest.1,s.2+t.2+z.2+1+rest.2)

theorem prepared (d : ℕ) (L : Layout) :
    (prepare (List.replicate d ()) (L.map raw)).1 = L.map (store d) := by
  induction L <;> simp [prepare,store,raw,pad_word, *]

theorem prep_steps (clock : Emit.Strip) (L : List (Segment Bits)) :
    (prepare clock L).2 = L.length * (3*(clock.length+1)+1) + 1 := by
  induction L with
  | nil => simp [prepare]
  | cons u L ih => simp only [prepare,pad_steps,ih,List.length_cons]; ring

/-- Pad an address and translate it. For the absent second wire of a
single-qubit gate, write zeros directly. -/
def address (clock : Emit.Strip) (L : List (Segment Bits)) (x : Bits) : Bits × ℕ :=
  let p := pad clock x
  let a := translate p.1 L
  (a.1,p.2+a.2)

def issue (clock : Emit.Strip) (L : List (Segment Bits)) (g : Emit.Record) : Bits × ℕ :=
  let data := prepare clock L
  let (t,u,x,y) := match g with
    | .h i => (false,false,address clock data.1 i,pad clock [])
    | .t i => (false,true,address clock data.1 i,pad clock [])
    | .cnot i j => (true,false,address clock data.1 i,address clock data.1 j)
  (t::u::(x.1++y.1),data.2 + x.2 + y.2 + (2+2*clock.length))

def send (N : ℕ) (L : Layout) (g : Gate n) : Bits × ℕ :=
  issue (List.replicate (digits N) ()) (L.map raw) (Emit.input g)

theorem ambient (hN : 0 < N) : N < 2^digits N := by
  have hh : 2*N ≤ 2^digits N := Nat.le_pow_clog (by decide) _
  omega

theorem address_eq {e : Fin n ↪ Fin N} {L : Layout} (hN : 0 < N)
    (h : Maps e L) (i : Fin n) :
    (address (List.replicate (digits N) ()) (L.map (store (digits N))) i.val.bits).1 =
      word (digits N) (e i).val := by
  have h₁ : n ≤ N := by simpa using Fintype.card_le_of_injective e e.injective
  simp only [address,pad_word]
  rw [translate_eq h.1 (i.isLt.trans_le h₁ |>.trans (ambient hN))
    (by rw [h.2]; exact (e i).isLt.trans (ambient hN)),h.2]

private theorem append_word (d x : ℕ) (tail : Bits) :
    word d x ++ tail = Binary.put d x tail := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    unfold word at *
    rw [Binary.put,List.cons_append,ih,Binary.put]

theorem send_eq {e : Fin n ↪ Fin N} {L : Layout} (hN : 0 < N)
    (h : Maps e L) (g : Gate n) :
    (send N L g).1 = Binary.emit (Gate.relocate e g) [] := by
  have hz : (pad (List.replicate (digits N) ()) []).1 = word (digits N) 0 :=
    by simpa only [Nat.zero_bits] using pad_word (digits N) 0
  cases g <;> simp only [send,issue,Emit.input,Gate.relocate,Binary.emit,prepared,
    address_eq hN h,hz,append_word] <;> rfl

theorem pad_length (clock : Emit.Strip) (xs : Bits) : (pad clock xs).1.length = clock.length := by
  induction clock generalizing xs with
  | nil => rfl
  | cons _ ds ih => simp only [pad,ih,List.length_cons]

theorem prepare_length (clock : Emit.Strip) (L : List (Segment Bits)) :
    (prepare clock L).1.length = L.length := by
  induction L with
  | nil => rfl
  | cons u L ih => simp only [prepare,ih,List.length_cons]

theorem address_cost (clock : Emit.Strip) (L : List (Segment Bits)) (x : Bits) :
    (address clock (prepare clock L).1 x).2 ≤
      clock.length+1+(L.length+1)*(3*(clock.length+1)+1) := by
  have hh := translate_steps (pad clock x).1 (prepare clock L).1
  rw [prepare_length,pad_length] at hh
  simp only [address,pad_steps]
  exact Nat.add_le_add_left hh _

theorem issue_cost (clock : Emit.Strip) (h : 0 < clock.length) (L : List (Segment Bits))
    (g : Emit.Record) : (issue clock L g).2 ≤ 64*(L.length+1)*clock.length := by
  have h₁ : L.length ≤ L.length * clock.length := Nat.le_mul_of_pos_right _ h
  have h₂ : 0 ≤ L.length*clock.length := by omega
  cases g with
  | h i | t i =>
    have := address_cost clock L i
    simp only [issue,pad_steps,prep_steps]
    nlinarith
  | cnot i j =>
    have hi := address_cost clock L i
    have hj := address_cost clock L j
    simp only [issue,prep_steps]
    nlinarith

theorem send_cost (hN : 0 < N) (L : Layout) (g : Gate n) :
    (send N L g).2 ≤ 64*(L.length+1)*digits N := by
  have hh : 0 < (List.replicate (digits N) ()).length := by
    rw [List.length_replicate]
    exact digits_pos hN
  simpa only [send,List.length_map,List.length_replicate] using
    issue_cost _ hh (L.map raw) (Emit.input g)

end UnitaryQFT.Preprocessing.Translate
