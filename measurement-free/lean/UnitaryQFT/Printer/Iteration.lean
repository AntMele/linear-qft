import UnitaryQFT.Printer.Projection
import UnitaryQFT.Printer.Choice

/-! One fixed step program is run at all levels. Each call receives the original input, the current level and the preceding result. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {r : T → S} {k n g h a b : S → ℕ} {z : S → ℕ → Cell}

def Frame.atLevel (S : Frame) (n : S → ℕ) (z : S → ℕ → Cell) : Frame where
  Ix := (i : S) × Fin (n i)
  p i := S.p i.1
  bank i := S.bank i.1
  input i := .pair (S.input i.1) (.pair (.num i.2.val) (z i.1 i.2.val))

theorem Along.level : Along (S.atLevel n z) S Sigma.fst :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,(Quick.input _).left⟩

theorem levelValue (u : FastNat S n) :
    FastNat (S.atLevel n z) (fun i => i.2.val) :=
  ⟨(Quick.input _).right.left,((u.pull Along.level).bits.le fun i => i.2.isLt.le)⟩

theorem levelTiny (u : Tiny S n) :
    Tiny (S.atLevel n z) (fun i => i.2.val) :=
  (u.pull (Along.level (n:=n) (z:=z)).toOver).le (fun i => i.2.isLt.le)

theorem atLevel {n : ℕ} {c : Run} {f : ℕ → Cell → Run} {x : ℕ → Cell} {d : ℕ}
    (b : c.out = x 0)
    (u : ∀ i, i < n → (f i (x i)).out = x (i+1))
    (v : ∀ i, i < n → (f i (x i)).cost ≤ d) :
    (iterate f c n).out = x n ∧ (iterate f c n).cost ≤ c.cost+(d+(n.size+1))*n := by
  induction n with
  | zero => exact ⟨b,by simp [iterate]⟩
  | succ n ih =>
    obtain ⟨he,hc⟩ := ih (fun i hi => u i (by omega)) (fun i hi => v i (by omega))
    dsimp only [iterate]
    rw [he]
    refine ⟨u n (Nat.lt_succ_self _),?_⟩
    rw [Nat.mul_succ]
    have := v n (Nat.lt_succ_self n)
    have ht : n.size ≤ (n+1).size := Nat.size_le_size (Nat.le_succ n)
    have hs := Nat.mul_le_mul_right n (Nat.add_le_add_left (Nat.add_le_add_right ht 1) d)
    omega

theorem Builds.loop (u : FastNat S n) (b : Tiny S n)
    (v : Builds S g (fun i => z i 0))
    (w : Builds (S.atLevel n z) (fun i => g i.1) (fun i => z i.1 (i.2.val+1))) :
    Builds S g (fun i => z i (n i)) := by
  obtain ⟨a,ha,ta⟩ := u.quick
  obtain ⟨p,hp,tp⟩ := v
  obtain ⟨q,hq,e,tq⟩ := w
  have h (i : S) := atLevel (c:=p.run (S.bank i) (S.input i)) (n:=n i) (x:=z i)
    (f:=fun j y => q.run (S.bank i) (.pair (S.input i) (.pair (.num j) y)))
    (d:=(g i+1)*units S e i) (hp i) (fun j hj => hq ⟨i,j,hj⟩) (fun j hj => tq ⟨i,j,hj⟩)
  have he (i : S) : (a.run (S.bank i) (S.input i)).out.val = n i := congrArg Cell.val (ha i)
  refine ⟨.loop a p q,fun i => ?_,?_⟩
  · dsimp only [Out,Prog.run]
    rw [he]
    exact (h i).1
  · have hb : Budget S g (fun i => (g i+1)*units S e i) := ⟨e,fun _ => le_rfl⟩
    have hn := (Budget.inc u.bits).scale g
    apply (((ta.scale g).add (tp.add ((hb.add hn).product b))).add hn).le
    intro i
    dsimp only [Time,Prog.run]
    rw [he]
    exact Nat.add_le_add_right (Nat.add_le_add_left (h i).2 _) _

theorem FastNat.iterate {x : S → ℕ → ℕ} (u : FastNat S n) (b : Tiny S n)
    (v : FastNat S (fun i => x i 0))
    (w : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) → FastNat T (fun i => x (r i) (j i)) →
      FastNat T (fun i => x (r i) (j i+1)))
    (t : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) → Narrow T (fun i => x (r i) (j i))) :
    FastNat S (fun i => x i (n i)) := by
  refine ⟨Builds.loop (z:=fun i j => .num (x i j)) u b v.quick ?_,
    t (Along.id S) u (fun _ => le_rfl)⟩
  have h : Along (S.atLevel n (fun i j => .num (x i j))) S Sigma.fst := Along.level
  exact (w h (levelValue u) (fun i => i.2.isLt) ⟨(Quick.input _).right.right,
    t h (levelValue u) (fun i => i.2.isLt.le)⟩).quick

end UnitaryQFT.Preprocessing.Wired.Printer
