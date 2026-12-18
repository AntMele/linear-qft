import LinearQFT.Classical.Layer

/-! A pass writes one bit per label. No operation on a p-bit word is
treated as a single decoder instruction. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

variable {m h p d D k : ℕ} {a : Mem} {G : Graph m h} {l : Env} {r : Registers m h}
  {w : Bank} {v : Var} {b : Dim} {x y : Val} {s : Shape Dim}

theorem tab_frame {u : Bank} (hu : u ≠ w) :
    (tab w x v b y).exec s l a u = a u := by rw [tab_exec,write_other _ _ _ hu]

theorem tab_row {row : ℕ} (ht : row ≠ x.eval s a l) :
    (tab w x v b y).exec s l a w row = a w row := by rw [tab_exec,write_row _ _ _ ht]

theorem tab_value {row j : ℕ} (ht : x.eval s a l = row) (hj : j < s.extent b) :
    (tab w x v b y).exec s l a w row j = y.eval s a (Function.update l v j) := by
  rw [tab_exec,ht,write_here,if_pos hj]

@[simp] theorem eval_zero : (0 : Val).eval s a l = 0 := by simp only [eval,Nat.zero_min]

theorem digit_prev (n k z : ℕ) {j : ℕ} (hj : j < k) :
    digit (n + 2^k*z) j = digit n j := by
  have he (x : ℕ) : digit (x % 2^k) j = digit x j := by
    simp [digit_if,Nat.testBit_mod_two_pow,hj]
  rw [← he, Nat.add_mul_mod_self_left, he]

theorem digit_new {n k z : ℕ} (hn : n < 2^k) (hz : z < 2) :
    digit (n + 2^k*z) k = z := by
  rw [digit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hn,
    zero_add, Nat.mod_eq_of_lt hz]

theorem write_spec {u : Mask m} (hr : AtLayer a k r) (hu : HasMask (a .guess 0) u)
    (hk : k < p) (hl : l .layer = k) (hw : ∀ i, r.written i < 2^k) :
    let b := writeBits.exec (shape m h p d D) l a
    let mask := u ∆ r.last
    (∀ v, v ≠ .last → v ≠ .labels → b v = a v) ∧
      AtLayer b (k+1)
        ⟨mask,r.carry,fun i => r.written i + 2^k * if i ∈ mask then 1 else 0⟩ := by
  let s := shape m h p d D
  let b := exec s l a (tab .last 0 .msg .m nextBit)
  let c := exec s l b (tab .labels (.reg .layer) .msg .m (.load .last 0 (.reg .msg)))
  let mask := u ∆ r.last
  have hf (v : Bank) (h1 : v ≠ .last) (h2 : v ≠ .labels) : c v = a v :=
    (tab_frame h2).trans (tab_frame h1)
  have hc : c .last = b .last := tab_frame (by decide)
  have hm : HasMask (b .last 0) mask := by
    intro i
    unfold b
    rw [tab_value eval_zero i.isLt]
    exact nextBit_spec hu hr.last (Function.update_self _ _ _)
  have hl' : (reg .layer : Val).eval s b l = k := by
    rw [eval,hl]; exact min_eq_left (show k ≤ limit m h p d D by unfold limit; omega)
  refine ⟨hf, ?_, ?_, ?_⟩
  · change HasMask (c .last 0) mask
    rw [hc]; exact hm
  · intro j
    change c .carry 0 j = r.carry j
    rw [hf _ (by decide) (by decide),hr.carry]
  intro j hj i
  change c .labels j i = digit (r.written i + 2^k * if i ∈ mask then 1 else 0) j
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he|hlt
  · subst j
    rw [digit_new (hw i) (by split <;> decide)]
    unfold c
    rw [tab_value hl' i.isLt]
    have hi : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
    simp only [eval,Function.update_self,Nat.zero_min,s,cap_eq,min_eq_left hi]
    exact loadMask hm _ (by unfold limit; omega)
  · rw [digit_prev _ _ _ hlt]
    unfold c
    rw [tab_row (show j ≠ (reg .layer : Val).eval s b l by omega)]
    have hb' : b .labels = a .labels := tab_frame (by decide)
    rw [hb', hr.written _ hlt]

end LinearQFT.DecodeRAM
