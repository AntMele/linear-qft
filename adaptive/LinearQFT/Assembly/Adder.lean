import LinearQFT.Assembly.Words

/-!
Ripple-carry addition and subtraction with a fixed auxiliary wire.
Unrolling the recursion visits the bits in increasing order for the
majorities and in decreasing order for the uncomputations.
-/

namespace LinearQFT.Assembly
open Circuit Adder Resource

variable {S : Set Wire} {P : ℕ}

def majTape (i j k : Wire) : Tape := [.cx i j,.cx i k] ++ toff j k i
def umaTape (i j k : Wire) : Tape := toff j k i ++ [.cx i k,.cx k j]

theorem maj_correct (i j k : Wire) : Rev S (three i j k) maj (majTape i j k) :=
  (((Rev.cx i j).left (one k)).seq
    (((Rev.cx i k).left (one j)).view (View.swapLast _ _ _))).seq
    ((toff_correct j k i).view ((View.assoc _ _ _).trans (View.comm _ _)))

theorem uma_correct (i j k : Wire) : Rev S (three i j k) uma (umaTape i j k) := by
  have hm : Rev S (three i j k) majorityStep (toff j k i) :=
    (toff_correct j k i).view ((View.assoc _ _ _).trans (View.comm _ _))
  apply ((hm.seq (((Rev.cx i k).left (one j)).view (View.swapLast _ _ _))).seq
    ((((Rev.cx k j).view (View.comm _ _)).right (one i)).view (View.assoc _ _ _))).tape
  simp [umaTape]

def ripple : ℕ → Span → Span → Wire → Tape
  | 0,_,_,_ => []
  | p+1,x,y,k =>
    majTape (x.get 0) (y.get 0) k ++
    ripple p (x.drop 1) (y.drop 1) (x.get 0) ++
    umaTape (x.get 0) (y.get 0) k

@[simp] theorem ripple_length (p : ℕ) (x y : Span) (k : Wire) :
    (ripple p x y k).length = 42*p := by
  induction p generalizing x y k with
  | zero => rfl
  | succ p ih => simp only [ripple,List.length_append,majTape,umaTape,List.length_cons,
      List.length_nil,toff_length,ih]; omega

@[simp] theorem ripple_unitary (p : ℕ) (x y : Span) (k : Wire) :
    UnitaryTape (ripple p x y k) := by
  have c (i j k l : Wire) : UnitaryTape [.cx i j,.cx k l] := by simp [UnitaryTape,Pulse.direct]
  induction p generalizing x y k with
  | zero => simp [ripple,UnitaryTape]
  | succ p ih => simp only [ripple,majTape,umaTape,unitary_append,c,toff_unitary,ih,and_self]

theorem ripple_precision (p : ℕ) (x y : Span) (k : Wire) (h : 3 ≤ P) :
    Precision P (ripple p x y k) := by
  have c (i j k l : Wire) : Precision P [.cx i j,.cx k l] := by simp [Precision,Pulse.precision]
  induction p generalizing x y k with
  | zero => simp [ripple,Precision]
  | succ p ih => simp only [ripple,majTape,umaTape,precision_append,c,toff_precision _ _ _ h,ih,and_self]

theorem ripple_correct (p : ℕ) (x y : Span) (k : Wire) :
    Rev S (pair (words x y p) (one k)) carryAdd (ripple p x y k) := by
  induction p generalizing x y k with
  | zero =>
    have hz (x : Word 0) : x = 0 := by
      apply ZMod.val_injective _
      have h := ZMod.val_lt x
      simp at h
      simpa using h
    apply Rev.skip.change
    rintro ⟨⟨a,b⟩,c⟩
    change ((a,b),c) = ((a,withCarry a b c),c)
    rw [hz (withCarry a b c),hz b]
  | succ p ih =>
    have hh : Rev S (pair (words (x.drop 1) (y.drop 1) p) (three (x.get 0) (y.get 0) k))
        step (ripple (p+1) x y k) :=
      (((maj_correct _ _ _).right _).seq (((ih _ _ _).left _).view
        (View.zoomBits _ _ _ _ _ p))).seq ((uma_correct _ _ _).right _)
    apply (hh.view (View.gatherBits x y k p).symm).change
    intro z
    rw [Equiv.symm_symm, step_correct, Equiv.apply_symm_apply]

def carry : Wire := ⟨.carry,0⟩
def add (p : ℕ) (x y : Span) : Tape := [.reset carry] ++ ripple p x y carry
def sub (p : ℕ) (x y : Span) : Tape := [.reset carry] ++ undo (ripple p x y carry)

theorem own_one (k : Wire) (hk : k ∈ S) : Owned S (one k) :=
  ⟨fun a b _ => Subsingleton.elim (α := Unit) a b,by rintro _ ⟨i,rfl⟩; exact hk⟩

theorem add_correct (p : ℕ) (x y : Span) (hk : carry ∈ S) :
    Rev S (words x y p) (fun z => (z.1,z.2+z.1)) (add p x y) :=
  Rev.clean (own_one _ hk) Lists.singleton (ripple_correct p x y carry)
    (fun z => by rw [zeros_bool,carryAdd_false])

theorem sub_correct (p : ℕ) (x y : Span) (hk : carry ∈ S) :
    Rev S (words x y p) (fun z => (z.1,z.2-z.1)) (sub p x y) := by
  let f := fun z : Pair p × Bool => ((z.1.1,z.1.2-z.1.1-↑z.2.toNat),z.2)
  have he (z : Pair p × Bool) : f (carryAdd z) = z := by
    simp [f,carryAdd,withCarry,add_assoc]
  exact Rev.clean (own_one _ hk) Lists.singleton
    ((ripple_correct p x y carry).inverse (ripple_unitary _ _ _ _) he)
    (fun z => by simp [zeros_bool,f])

theorem Precision.undo {t : Tape} (h : Precision P t) : Precision P (Assembly.undo t) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have hh := h a (List.mem_reverse.mp ha)
  cases a <;> exact hh

@[simp] theorem add_length (p : ℕ) (x y : Span) : (add p x y).length = 42*p+1 := by
  simp [add]

@[simp] theorem sub_length (p : ℕ) (x y : Span) : (sub p x y).length = 42*p+1 := by
  simp [sub]

theorem add_precision (p : ℕ) (x y : Span) (h : 3 ≤ P) :
    Precision P (add p x y) :=
  (precision_append ..).mpr ⟨by simp [Precision,Pulse.precision],ripple_precision _ _ _ _ h⟩

theorem sub_precision (p : ℕ) (x y : Span) (h : 3 ≤ P) :
    Precision P (sub p x y) :=
  (precision_append ..).mpr ⟨by simp [Precision,Pulse.precision],(ripple_precision _ _ _ _ h).undo⟩

end LinearQFT.Assembly
