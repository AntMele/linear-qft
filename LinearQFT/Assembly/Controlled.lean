import LinearQFT.Assembly.Diagonal
import LinearQFT.Circuit.Controlled

/-! The tapes emitted for controlled phases and Toffoli. -/

namespace LinearQFT.Assembly
open Circuit

variable {p P : ℕ} {S : Set Wire} {A : Type} [Reg A] [Fintype A] [DecidableEq A]

def cp (i j : Wire) (z : Word p) : Tape :=
  [turn i (half z),turn j (half z),.cx i j,turn j (-half z),.cx i j]

def ccp (i j k : Wire) (z : Word p) : Tape :=
  cp i k (half z) ++ cp j k (half z) ++
    ([.cx i j] ++ cp j k (-half z) ++ [.cx i j])

def toff (i j k : Wire) : Tape :=
  [.H k] ++ ccp i j k (1 : Word 1) ++ [.H k]

@[simp] theorem cp_length (i j : Wire) (z : Word p) : (cp i j z).length = 5 := rfl
@[simp] theorem toff_length (i j k : Wire) : (toff i j k).length = 19 := rfl

@[simp] theorem cp_unitary (i j : Wire) (z : Word p) : UnitaryTape (cp i j z) := by
  simp [UnitaryTape,cp,turn,Pulse.direct]

@[simp] theorem toff_unitary (i j k : Wire) : UnitaryTape (toff i j k) := by
  have H (g : Wire) : UnitaryTape [.H g] := by simp [UnitaryTape,Pulse.direct]
  have C (g r : Wire) : UnitaryTape [.cx g r] := by simp [UnitaryTape,Pulse.direct]
  simp only [toff,ccp,unitary_append,H,C,cp_unitary,and_self]

theorem cp_precision (i j : Wire) (z : Word p) (h : p+1 ≤ P) : Precision P (cp i j z) := by
  simp [Precision,cp,turn,Pulse.precision,h]

theorem toff_precision (i j k : Wire) (h : 3 ≤ P) : Precision P (toff i j k) := by
  have H (g : Wire) : Precision P [.H g] := by simp [Precision,Pulse.precision]
  have C (g r : Wire) : Precision P [.cx g r] := by simp [Precision,Pulse.precision]
  simp only [toff,ccp,precision_append,H,C,cp_precision _ _ _ h,and_self]

theorem cp_correct (i j : Wire) (z : Word p) :
    Diag S (pair (one i) (one j)) (fun a => both z a.1 a.2) (cp i j z) :=
  ((((Diag.single i (half z)).left (one j)).mul
    ((Diag.single j (half z)).right (one i))).mul
    (Diag.parity i j (-half z))).change (fun a => both_eq z a.1 a.2)

theorem cp_at (x : Frame A) (i j : Pos A) (h : j ≠ i) (z : Word p) :
    Diag S x (fun a => both z (atBit a i) (atBit a j)) (cp (x i) (x j) z) :=
  ((cp_correct _ _ z).left _).view (View.two x i j h)

def three (i j k : Wire) := pair (pair (one i) (one j)) (one k)

theorem ccp_correct (i j k : Wire) (z : Word p) :
    Diag S (three i j k) (fun a => triple z a.1.1 a.1.2 a.2) (ccp i j k z) := by
  have hx : Diag S (three i j k) (fun a => both (half z) a.1.1 a.2) (cp i k (half z)) :=
    ((cp_correct i k (half z)).left (one j)).view (View.swapLast _ _ _)
  have hy (v : Word (p+1)) :
      Diag S (three i j k) (fun a => both v a.1.2 a.2) (cp j k v) :=
    ((cp_correct j k v).right (one i)).view (View.assoc _ _ _)
  exact ((hx.mul (hy (half z))).mul ((hy (-half z)).through ((Rev.cx i j).left (one k))
    (by simp [UnitaryTape,Pulse.direct]))).change (fun a => triple_eq z a.1.1 a.1.2 a.2)

theorem toff_correct (i j k : Wire) : Rev S (three i j k) ccx (toff i j k) := by
  have h := (Emit.H (S := S) (i := k)).right (pair (one i) (one j))
  exact ((h.seq (ccp_correct i j k (1 : Word 1)).emit).seq h).change sandwich

end LinearQFT.Assembly
