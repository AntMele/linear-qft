import LinearQFT.Assembly.Syndrome
import LinearQFT.Circuit.Round

/-! Initial checks and fresh, independently twirled copies. Every fair
coin is included in the length of the physical record. -/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Factory Decoder DecodeRAM

variable {S : Set Wire} {P p m h w : ℕ} {a : Mem}

def seedTape (y z : Row) (p h : ℕ) :=
  clear (checks y z p h) (checkOrder p h) ++ (exactGroup y p h ++ exactGroup z p h)

def makeTape (x : Row) (w : ℕ) (u : Wires p m) :=
  toss (groupOrder p m) u ++ (clear (group x p m) (groupOrder p m) ++ newGroup x w u)

def roundTraces (x y z : Row) (p h w d D : ℕ) (a : Mem) : Traces :=
  follow (traceOf (makeTape (p := p) (m := 4*h) x w)) (corrections x y z p h d D a)

theorem init_correct {A : Type} [Reg A] [Fintype A] [DecidableEq A] (input : Frame A)
    {y z : Row} (hc : Good S (checks y z p h)) :
    Realizes (S ∪ Set.range (checks y z p h)) S input (pair input (checks y z p h))
      (Factory.init A p h) (fixed (seedTape y z p h)) :=
  (Exec.append hc (Lists.checks p h)
    ((exact_group_correct y p h).both (exact_group_correct z p h))).fixed

theorem make_correct (ha : Arithmetic S p) (x y z : Row) (w : ℕ)
    (hx : Good S (group x p (4*h))) :
    Realizes (S ∪ Set.range (group x p (4*h))) S (checks y z p h)
      (pair (group x p (4*h)) (checks y z p h))
      (Process.prepare (Factory.coins p (4*h)) (fresh w) (Checks p h))
      (traceOf (makeTape (p := p) (m := 4*h) x w)) := by
  rw [coins_uniform,Process.prepare]
  let r := fun u : Wires p (4*h) =>
    clear (group x p (4*h)) (groupOrder p (4*h)) ++ newGroup x w u
  have hh := Exec.coins (I := Wires p (4*h))
    (F := fun u => Process.single (prependKet (Checks p h) (fresh w u)))
    (t := fun u _ => r u) (x := checks y z p h) (Lists.group p (4*h))
    (fun u => Exec.prepend hx (Lists.group p (4*h)) (new_group_correct ha x w u))
  exact ⟨_,hh,fun o => ⟨o.1,rfl⟩⟩

theorem round_correct (ha : Arithmetic S p) (x y z : Row) (C : Code h) (w : ℕ)
    (ht : Tables C.graph a) (hx : Good S (group x p (4*h))) :
    Realizes (S ∪ Set.range (group x p (4*h))) (S ∪ Set.range (checks y z p h))
      (checks y z p h) (group x p (4*h)) (Factory.round C p w)
      (roundTraces x y z p h w C.d C.D a) :=
  (make_correct ha x y z w hx).seq (controller_correct ha x y z C ht)

theorem seed_budget (y z : Row) (h : ℕ) (hp : p+1 ≤ P) :
    Budget P ((2*h)*((5*p+4)*p)) (seedTape y z p h) := by
  have hc := Budget.clear (P := P) (checks y z p h) (checkOrder p h)
  rw [(Lists.checks _ _).length, ← width, checks_width] at hc
  exact (hc.append ((exact_group_budget y h hp).append
    (exact_group_budget z h hp))).enlarge (le_of_eq (by ring))

theorem make_budget (x : Row) (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p) (w : ℕ)
    (u : Wires p m) : Budget P ((5*w+100)*m*p) (makeTape x w u) := by
  have ht := toss_budget (P := P) (A := Wires p m) (Lists.group p m) u
  have hc := Budget.clear (P := P) (group x p m) (groupOrder p m)
  rw [(Lists.group _ _).length, ← width,wires_width] at hc
  rw [wires_width] at ht
  exact (ht.append (hc.append (new_group_budget x w u hp h3 h1))).enlarge (le_of_eq (by ring))

theorem round_budget (x y z : Row) (hp : p+1 ≤ P) (h3 : 3 ≤ P) (h1 : 0 < p)
    (h w d D : ℕ) (a : Mem) :
    Within P ((roundFactor w d+2)*(4*h)*p) (roundTraces x y z p h w d D a) := by
  have hc := controller_budget (show p ≤ P by omega) h3 x y z h d D a
  exact ((Within.all (make_budget x hp h3 h1 w)).seq hc).enlarge
    (by unfold roundFactor; nlinarith [fix_bound h1 h d])

end LinearQFT.Assembly
