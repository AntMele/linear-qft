import LinearQFT.Classical.Subtract
import LinearQFT.Factory.Ideal

/-!
The four arrays are the measurement records of the two check passes.
The subtraction order in the second pass compensates for the swap. The
final arrays give the exact two labels used by the quantum correction
on that branch. The input to this program never includes the true errors.
-/

namespace LinearQFT.DecodeRAM
open Decoder Factory Resource RAM RAM.Expr RAM.Cmd

def save : Code :=
  loop .layer .p (tab .firstAnswer (.reg .layer) .msg .m
    (.load .labels (.reg .layer) (.reg .msg)))

def decoder : Code :=
  subtractWords .right .left ▷ stream ▷ save ▷ subtractWords .secondLeft .secondRight ▷ stream

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h} {l : Env}

theorem save_spec {x : Fin m → Word p} (hx : Words (a .labels) x) (l : Env) :
    let b := save.exec (shape m h p d D) l a
    (∀ k, k ≠ .firstAnswer → b k = a k) ∧ Words (b .firstAnswer) x := by
  let s := shape m h p d D
  let I := fun n (b : Mem) => (∀ k, k ≠ .firstAnswer → b k = a k) ∧
    ∀ j, j < n → ∀ i : Fin m, b .firstAnswer j i = digit (x i).val j
  change I (s.extent .p) (save.exec s l a)
  unfold save
  apply loop_spec I (by simp [I])
  intro k b hkp hi
  have hk : k < p := hkp
  have hw : k ≤ limit m h p d D := by unfold limit; omega
  have he : (reg .layer : Val).eval s b (Function.update l .layer k) = k := by
    rw [eval,Function.update_self]
    exact min_eq_left hw
  refine ⟨fun z hz => (tab_frame hz).trans (hi.1 _ hz),?_⟩
  intro j hj i
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he'|hlt
  · subst j
    rw [tab_value he i.isLt]
    have hm : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
    have hh : digit (x i).val k ≤ limit m h p d D := (digit_lt _ _).le.trans
      (by unfold limit; omega)
    simp only [eval,Function.update_self,Function.update_of_ne (show Var.layer ≠ Var.msg by decide),
      s,cap_eq,min_eq_left hm,min_eq_left hw,hi.1 .labels (by decide),hx k hk i,min_eq_left hh]
  · rw [tab_row (show j ≠ (reg .layer : Val).eval s b (Function.update l .layer k) by omega)]
    exact hi.2 j hlt i

theorem save_tables {b : Mem} (hf : ∀ k, k ≠ .firstAnswer → b k = a k) (ht : Tables G a) :
    Tables G b := by
  constructor
  · rw [hf .col (by decide)]; exact ht.col
  · rw [hf .row (by decide)]; exact ht.row
  · rw [hf .rowLen (by decide)]; exact ht.rowLen
  · rw [hf .adjacent (by decide)]; exact ht.adjacent
  · rw [hf .adjLen (by decide)]; exact ht.adjLen

structure Inputs (a : Mem) (o : Checks p h) : Prop where
  left : Words (a .left) (fun i => (o.1 i).1)
  right : Words (a .right) (fun i => (o.1 i).2)
  secondLeft : Words (a .secondLeft) (fun i => (o.2 i).1)
  secondRight : Words (a .secondRight) (fun i => (o.2 i).2)

def Answers (b : Mem) (x : Batch p m) :=
  Words (b .firstAnswer) (us x) ∧ Words (b .labels) (vs x)

theorem decoder_spec (C : Decoder.Code h) (o : Checks p h)
    (ht : Tables C.graph a) (ho : Inputs a o) (l : Env) :
    Answers (decoder.exec (shape (4*h) h p C.d C.D) l a) (estimate C o) := by
  let s := shape (4*h) h p C.d C.D
  let b := (subtractWords .right .left).exec s l a
  let c := stream.exec s l b
  let e := save.exec s l c
  let f := (subtractWords .secondLeft .secondRight).exec s l e
  have h₁ := subtract_spec ho.right ho.left (by decide) (by decide) l
    (m := 4*h) (d := C.d) (D := C.D)
  have ht₁ := h₁.1.tables ht
  have h₂ := stream_spec ht₁ C.regular C.bounded h₁.2 l
  have ht₂ := h₂.1.tables ht₁
  have h₃ := save_spec (a := c) h₂.2 l (h := h) (d := C.d) (D := C.D)
  have ht₃ := save_tables h₃.1 ht₂
  have hL : Words (e .secondLeft) (fun i => (o.2 i).1) := by
    have hh : e .secondLeft = a .secondLeft := (h₃.1 .secondLeft (by decide)).trans
      ((h₂.1 .secondLeft (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide)).trans (h₁.1 _ (by decide) (by decide)))
    rw [hh]; exact ho.secondLeft
  have hR : Words (e .secondRight) (fun i => (o.2 i).2) := by
    have hh : e .secondRight = a .secondRight := (h₃.1 .secondRight (by decide)).trans
      ((h₂.1 .secondRight (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide)).trans (h₁.1 _ (by decide) (by decide)))
    rw [hh]; exact ho.secondRight
  have h₄ := subtract_spec hL hR (by decide) (by decide) l
    (m := 4*h) (d := C.d) (D := C.D)
  have ht₄ := h₄.1.tables ht₃
  have h₅ := stream_spec ht₄ C.regular C.bounded h₄.2 l
  constructor
  · have hh : stream.exec s l f .firstAnswer = e .firstAnswer :=
      (h₅.1 .firstAnswer (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans (h₄.1 _ (by decide) (by decide))
    change Words (stream.exec s l f .firstAnswer) (C.dec (recorded o.1))
    rw [hh]
    exact h₃.2
  · have heq : -recorded o.2 = (fun i => (o.2 i).1) - (fun i => (o.2 i).2) := by
      funext i; simp [recorded]
    change Words (stream.exec s l f .labels) (C.dec (-recorded o.2))
    rw [heq]
    exact h₅.2

end LinearQFT.DecodeRAM
