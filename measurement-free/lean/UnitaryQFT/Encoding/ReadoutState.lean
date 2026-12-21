import UnitaryQFT.Encoding.ReadoutScatter

/-! State invariant for Appendix I. Fix the output of the mathematical
scan on an arbitrary received string. In each plane the circuit uses
only lower bits of that output, so the argument applies even when the
scan returns an incorrect label. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding Seed
variable {q k : ℕ} {I S : Type}

/-- Keep the state of the addition network, the incoming carry for
each noisy sum, and the previous bit of each noise word. -/
abbrev Memory (S I : Type) := S × (I → Bool) × (I → Bool)
abbrev Advance (S I : Type) (k : ℕ) := S × LinearQFT.Bits k → S × (I → Bool)

def register (s : (Fin k → Word q) → ℕ → S) (R : I → Row k)
    (t : Fin k → Word q) (e : I → Word q) (n : ℕ) : Memory S I :=
  (s t n,fun i => incoming ((R i).lift t) (e i) n,fun i => previous (e i) n)

def offsetInput (step : Advance S I k) (v : Memory S I) (y : I → Bool) :=
  fun i => y i ^^ v.2.1 i ^^ (step (v.1,fun _ => false)).2 i ^^ v.2.2 i

def afterBit (step : Advance S I k) (v : Memory S I) (y : I → Bool)
    (b : LinearQFT.Bits k) : Memory S I :=
  let u := step (v.1,b)
  let error := fun i => y i ^^ u.2 i ^^ v.2.1 i
  (u.1,fun i => carryBit (u.2 i) (error i) (v.2.1 i),error)

def readBit (step : Advance S I k) (D : (I → Bool) → LinearQFT.Bits k)
    (z : Memory S I × (I → Bool)) :=
  let b := D (offsetInput step z.1 z.2)
  (afterBit step z.1 z.2 b,b)

structure Valid (s : (Fin k → Word q) → ℕ → S) (step : Advance S I k)
    (R : I → Row k) : Prop where
  start : ∀ t u, s t 0 = s u 0
  next : ∀ t (j : Fin q), step (s t j.val,message t j) =
    (s t (j.val+1),fun i => bit ((R i).lift t) j)

variable {s : (Fin k → Word q) → ℕ → S} {step : Advance S I k}
  {R : I → Row k} {t u : Fin k → Word q}

theorem Valid.low (h : Valid s step R) {n : ℕ} (hn : n ≤ q)
    (ht : ∀ i, ∀ j : Fin q, j.val < n → bit (t i) j = bit (u i) j) :
    s t n = s u n := by
  induction n with
  | zero => exact h.start t u
  | succ n ih =>
    let j : Fin q := ⟨n,hn⟩
    have hu : message t j = message u j := funext fun i => ht i j (Nat.lt_succ_self _)
    have hs : s t j.val = s u j.val := ih (by omega) fun i l hl => ht i l (by omega)
    have ht' := h.next t j
    rw [hu,hs,h.next] at ht'
    exact (congrArg Prod.fst ht').symm

theorem Valid.zero_plane (h : Valid s step R) (t : Fin k → Word q) (j : Fin q) (i : I) :
    (step (s t j.val,fun _ => false)).2 i = (R i).offset t j := by
  let v := Seed.update t j (fun _ => false)
  have he (r) (l : Fin q) (hl : l.val < j.val) : bit (v r) l = bit (t r) l := by
    have : l ≠ j := by intro hl'; subst l; omega
    simp [v,Seed.update_bit,this]
  have hl (r) : (v r).val % 2^j.val = (t r).val % 2^j.val := by
    apply Nat.eq_of_testBit_eq
    intro l
    by_cases h' : l < j.val
    · simpa only [bit,Nat.testBit_mod_two_pow,decide_eq_true h',Bool.true_and] using
        he r ⟨l,h'.trans j.isLt⟩ h'
    · simp [Nat.testBit_mod_two_pow,h']
  have hz : message v j = fun _ => false := by
    funext r
    simp [v,message,Seed.update_bit]
  have h0 (a : Row k) : a.encode (fun _ => false) = false := by
    induction a <;> simp [Row.encode, *]
  rw [← h.low j.isLt.le he,← hz,h.next]
  change bit ((R i).lift v) j = _
  rw [Row.plane,hz,h0,Row.offset_low hl,Bool.false_xor]

theorem Valid.input (h : Valid s step R) (t : Fin k → Word q) (e : I → Word q)
    (j : Fin q) :
    offsetInput step (register s R t e j.val) (col (received R t e) j) =
      adjusted R t e j := by
  funext i
  simp only [offsetInput,register,col,received,h.zero_plane,adjusted,carry,incoming]

theorem Valid.output (h : Valid s step R) (t : Fin k → Word q) (e : I → Word q)
    (j : Fin q) :
    afterBit step (register s R t e j.val) (col (received R t e) j) (message t j) =
      register s R t e (j.val+1) := by
  have he (i) : (bit ((R i).lift t + e i) j ^^ bit ((R i).lift t) j ^^
      incoming ((R i).lift t) (e i) j.val) = bit (e i) j := by
    rw [addition_bit]
    change (bit _ _ ^^ bit (e i) j ^^ carry _ _ j ^^ bit _ _ ^^ carry _ _ j) = _
    generalize bit ((R i).lift t) j = a
    generalize bit (e i) j = b
    generalize carry ((R i).lift t) (e i) j = c
    cases a <;> cases b <;> cases c <;> rfl
  simp only [afterBit,register,col,received,h.next,he,incoming_step,previous]

theorem scan_prefix (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k)
    (y : I → Word q) {n m : ℕ} (hn : n ≤ m) (hm : m ≤ q)
    (i : Fin k) (j : Fin q) (hj : j.val < n) :
    bit (scan R D y m i) j = bit (scan R D y n i) j := by
  induction m,hn using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [scan,dif_pos (show m < q from hm),Seed.update_bit,if_neg,ih (by omega)]
    exact fun h => by have := congrArg Fin.val h; simp at this; omega

/-- On every input, the final scan output is a fixed point of the
decoder equations for all planes, including failed decoding events. -/
theorem scan_planes (R : I → Row k) (D : (I → Bool) → LinearQFT.Bits k)
    (y : I → Word q) (j : Fin q) :
    let t := scan R D y q
    D (adjusted R t (errors R y t) j) = message t j := by
  let t := scan R D y q
  let e := errors R y t
  let u := scan R D y j.val
  have hrec : received R t e = y := by funext i; simp [e,received,errors]
  have he := next_column R t e u j
    (fun i l hl => (scan_prefix R D y j.isLt.le le_rfl i l hl).symm)
  rw [hrec] at he
  change D (adjusted R t e j) = _
  rw [← he]
  funext i
  unfold message
  rw [scan_prefix R D y j.isLt le_rfl i j (by omega)]
  simp [scan,Seed.update_bit,u,j.isLt]

theorem Valid.read (h : Valid s step R) (D : (I → Bool) → LinearQFT.Bits k)
    (y : I → Word q) (j : Fin q) :
    let t := scan R D y q
    let e := errors R y t
    readBit step D (register s R t e j.val,col y j) =
      (register s R t e (j.val+1),message t j) := by
  let t := scan R D y q
  let e := errors R y t
  have hrec : received R t e = y := by funext i; simp [e,received,errors]
  have hi := h.input t e j
  have ho := h.output t e j
  rw [hrec] at hi ho
  have hd : D (adjusted R t e j) = message t j := scan_planes R D y j
  dsimp only [readBit]
  rw [hi,hd,ho]

end UnitaryQFT.Readout
