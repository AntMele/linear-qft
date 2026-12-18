import LinearQFT.Assembly.Footprint

/-! Addressed instructions for Figure 2(a), including the angle
corrections after measuring both halves of the consumed state. -/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Inject Resource Matrix

variable {A : Type} [Reg A] {x : Frame A} {S : Set Wire} {P p b q : ℕ}

structure Inputs (x : Frame A) (f g : A → Word p) (u v : Slice) : Prop where
  first : Projects x f u.get
  second : Projects x g v.get
  zeroFirst : f (zeros A) = 0
  zeroSecond : g (zeros A) = 0

def blocks (x : Span) (a p : ℕ) : Slice := ⟨x,a,p-a⟩
def temp (a : ℕ) : Slice := ⟨Assembly.transfer,a,0⟩
def upper (x : Span) (b q : ℕ) : Slice := ⟨x,b,2*b-(b+min b q)⟩
def lower (x : Span) (b q : ℕ) : Slice := ⟨x.drop (q-b),min b q,0⟩

theorem block_inputs (x : Span) (a p : ℕ) :
    Inputs (words x Assembly.transfer a) (firstAddend p a) (secondAddend p a)
      (blocks x a p) (temp a) where
  first := (Projects.scaledBits x a p a).left _
  second := by
    simpa only [temp,scaled,Nat.sub_self,pow_zero,one_mul] using
      (Projects.scaledBits Assembly.transfer a p p).right (word x a)
  zeroFirst := (block_addends p a).zeroF
  zeroSecond := (block_addends p a).zeroG

theorem adjacent_inputs (x y : Span) (b q : ℕ) :
    Inputs (pair (word x b) (word y q)) (leftInput b q) (rightInput b q)
      (upper x b q) (lower y b q) where
  first := (Projects.scaledBits _ _ _ _).left _
  second := (Projects.high _ _ _ _).right _
  zeroFirst := (adjacent_addends b q).zeroF
  zeroSecond := (adjacent_addends b q).zeroG

def coupleTape (c : Cell) (u v : Slice) (o : Pair p) :=
  (paddedAdd p u.get c.1 ++ paddedAdd p v.get c.2) ++
  observe (cell c p) (pairOrder p) o ++
  (gradientTape u.get o.2 ++ gradientTape v.get o.1)

variable [Fintype A] [DecidableEq A] {f g : A → Word p} {u v : Slice}

theorem first_correct (ha : Arithmetic S p) (c : Cell) (hf : Projects x f u.get) :
    Emit S (pair x (cell c p)) (perm (addR f)) (paddedAdd p u.get c.1) := by
  apply (((padded_correct ha hf c.1).left _).view (View.assoc _ _ _).symm).permute
  rintro ⟨a,y,z⟩
  simp [addR,addInto]

theorem second_correct (ha : Arithmetic S p) (c : Cell) (hg : Projects x g v.get) :
    Emit S (pair x (cell c p)) (perm (addS g)) (paddedAdd p v.get c.2) := by
  have he := ((View.refl x).prod (View.comm (word c.1 p) (word c.2 p))).trans
    (View.assoc _ _ _).symm
  apply (((padded_correct ha hg c.2).left _).view he).permute
  rintro ⟨a,y,z⟩
  simp [addS,addInto]

theorem correction_correct (h : Inputs x f g u v) (o : Pair p) :
    Emit S x (diagonal (correction f g o)) (gradientTape u.get o.2 ++ gradientTape v.get o.1) :=
  ((gradient_correct h.first h.zeroFirst o.2).mul
    (gradient_correct h.second h.zeroSecond o.1)).emit

theorem couple_correct (ha : Arithmetic S p) (c : Cell) (h : Inputs x f g u v) :
    Exec S (S ∪ Set.range (cell c p)) (pair x (cell c p)) x
      (coupleUse f g) (coupleTape (p := p) c u v) := by
  have hh := (first_correct ha c h.first).seq (second_correct ha c h.second)
  have hc := (Exec.coherent hh).pre (Exec.discard (Lists.pair p))
  exact hc.post (V := fun o => diagonal (correction f g o))
    (v := fun o : Pair p => gradientTape u.get o.2 ++ gradientTape v.get o.1)
    (fun o => Exec.coherent (correction_correct h o))

theorem couple_budget (hp : p ≤ P) (h3 : 3 ≤ P) (c : Cell) (u v : Slice) (o : Pair p) :
    Budget P (94*p+2) (coupleTape c u v o) := by
  have hc := observe_budget (P := P) (cell c p) (Lists.pair p) o
  rw [pair_width] at hc
  exact ((((padded_budget p u.get c.1 h3).append (padded_budget p v.get c.2 h3)).append hc).append
    ((gradient_budget _ _ hp).append (gradient_budget _ _ hp))).enlarge (by omega)

end LinearQFT.Assembly
