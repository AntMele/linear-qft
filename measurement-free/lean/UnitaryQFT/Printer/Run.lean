import UnitaryQFT.Printer.Budget

/-! The same straight-line program must work on every member of the family. We can reuse it after changing the input by another computation, and the two running times add. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

def Out (S : Frame) (a : Prog) (i : S) := (a.run (S.bank i) (S.input i)).out
def Time (S : Frame) (a : Prog) (i : S) := (a.run (S.bank i) (S.input i)).cost

def Builds (S : Frame) (g : S → ℕ) (f : S → Cell) : Prop :=
  ∃ a : Prog, (∀ i, Out S a i = f i) ∧ Budget S g (Time S a)

abbrev Quick (S : Frame) (f : S → Cell) := Builds S (fun _ => 0) f

structure Over (T S : Frame) (r : T → S) : Prop where
  scale : ∀ i, S.p (r i) = T.p i
  tables : ∀ i, S.bank (r i) = T.bank i

structure Along (T S : Frame) (r : T → S)  : Prop extends Over T S r where
  get : Quick T (fun i => S.input (r i))

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}

theorem Budget.pull (b : Budget S g x) (h : Over T S r) :
    Budget T (fun i => g (r i)) (fun i => x (r i)) := by
  obtain ⟨d,b⟩ := b
  refine ⟨d,fun i => ?_⟩
  simpa only [units,h.scale] using b (r i)

theorem Builds.mono (a : Builds S g f) (t : ∀ i, g i ≤ h i) : Builds S h f := by
  obtain ⟨c,ha,hc⟩ := a
  exact ⟨c,ha,hc.mono t⟩

theorem Builds.compose (a : Builds S g f) (b : Budget S h g) : Builds S h f := by
  obtain ⟨c,ha,hc⟩ := a
  exact ⟨c,ha,hc.compose b⟩

theorem Builds.scale (a : Quick S f) (g : S → ℕ) : Builds S g f :=
  a.mono fun _ => zero_le _

theorem Quick.input (S : Frame) : Quick S S.input :=
  ⟨.input,fun _ => rfl,Budget.const _ _ 1⟩

theorem Quick.literal (S : Frame) (k : ℕ) : Quick S (fun _ => .num k) :=
  ⟨.lit k,fun _ => rfl,Budget.const _ _ (k.size+1)⟩

theorem Builds.pair (a : Builds S g f) (b : Builds S g v) :
    Builds S g (fun i => .pair (f i) (v i)) := by
  obtain ⟨c,ha,hc⟩ := a
  obtain ⟨d,hb,hd⟩ := b
  exact ⟨.fork c d,fun i => congrArg₂ Cell.pair (ha i) (hb i),(hc.add hd).inc⟩

theorem Builds.left (a : Builds S g f) : Builds S g (fun i => (f i).left) := by
  obtain ⟨c,ha,hc⟩ := a
  exact ⟨.left c,fun i => congrArg Cell.left (ha i),hc.inc⟩

theorem Builds.right (a : Builds S g f) : Builds S g (fun i => (f i).right) := by
  obtain ⟨c,ha,hc⟩ := a
  exact ⟨.right c,fun i => congrArg Cell.right (ha i),hc.inc⟩

theorem Builds.bind {b : T → ℕ} (a : Builds S g f) (h : Over T S r)
    (u : Builds T b (fun i => S.input (r i))) (t : ∀ i, g (r i) ≤ b i) :
    Builds T b (fun i => f (r i)) := by
  obtain ⟨c,ha,hc⟩ := a
  obtain ⟨d,hb,hd⟩ := u
  refine ⟨.bind d c,fun i => ?_, (hd.add ((hc.pull h).mono t)).inc.le (fun i => ?_)⟩
  · change (c.run (T.bank i) (Out T d i)).out = _
    rw [hb,←h.tables]
    exact ha (r i)
  · change Time T d i + (c.run (T.bank i) (Out T d i)).cost + 1 ≤ _
    rw [hb,←h.tables]
    exact le_rfl

theorem Builds.pull (a : Builds S g f) (h : Along T S r) :
    Builds T (fun i => g (r i)) (fun i => f (r i)) :=
  a.bind h.toOver (h.get.scale _) fun _ => le_rfl

theorem Along.id (S : Frame) : Along S S (fun i => i) :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,Quick.input S⟩

theorem Along.comp {q : U → T} (a : Along T S r) (b : Along U T q) :
    Along U S (fun i => r (q i)) :=
  ⟨⟨fun i => (a.scale _).trans (b.scale i),fun i => (a.tables _).trans (b.tables i)⟩,
    a.get.pull b⟩

def Frame.restrict (S : Frame) (u : S → Prop) : Frame :=
  ⟨Subtype u, fun i => S.p i.val,fun i => S.input i.val,fun i => S.bank i.val⟩

theorem Along.restrict (S : Frame) (u : S → Prop) : Along (S.restrict u) S Subtype.val :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,Quick.input _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
