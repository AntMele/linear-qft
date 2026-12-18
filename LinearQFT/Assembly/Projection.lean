import LinearQFT.Assembly.Budget
import LinearQFT.Circuit.Modular
import LinearQFT.Blocks.Truncation

/-!
Projecting data bits into a word. We record the input address of every
CNOT, including the offset of a shortened or left-shifted block.
-/

namespace LinearQFT.Assembly
open Circuit Finset

inductive Source
  | lit (b : Bool)
  | wire (w : Wire)
deriving DecidableEq, Repr

structure Slice where
  start : Span
  width : ℕ
  shift : ℕ
deriving DecidableEq, Repr

def Slice.get (v : Slice) (j : ℕ) : Source :=
  if v.shift ≤ j ∧ j-v.shift < v.width then .wire (v.start.get (j-v.shift)) else .lit false

def load (s : Source) (y : Wire) : Tape :=
  match s with
  | .lit false => []
  | .lit true => [.X y]
  | .wire w => [.cx w y]

def copy (p : ℕ) (s : ℕ → Source) (y : Span) : Tape :=
  (List.finRange p).flatMap fun i : Fin p => load (s i) (y.get i)

variable {A B : Type} [Reg A] [Reg B] {S : Set Wire} {P p : ℕ}

def Reads (x : Frame A) (f : A → Bool) : Source → Prop
  | .lit b => ∀ a, f a = b
  | .wire w => ∃ i : Pos A, x i = w ∧ ∀ a, f a = atBit a i

def Projects (x : Frame A) (f : A → Word p) (s : ℕ → Source) :=
  ∀ j : Fin p, Reads x (fun a => bit (f a) j) (s j)

theorem Projects.literal (x : Frame A) (z : Word p) :
    Projects x (fun _ => z) (fun i => .lit (bit z i)) := fun _ _ => rfl

theorem Projects.self (x : Span) (p : ℕ) :
    Projects (word x p) (fun a => a) (Slice.get ⟨x,p,0⟩) := by
  intro j
  simp only [Slice.get,Nat.zero_le,Nat.sub_zero,j.isLt,and_self,if_true]
  exact ⟨j,rfl,fun _ => rfl⟩

theorem Projects.scaledBits (x : Span) (a p d : ℕ) :
    Projects (word x a) (fun z => scaled p d z.val) (Slice.get ⟨x,a,p-d⟩) := by
  intro j
  have he (z : Word a) : bit (scaled p d z.val) j =
      (decide (p-d ≤ j.val) && bit z (j.val-(p-d))) := by
    have hh : scaled p d z.val = ↑(z.val * 2^(p-d) : ℕ) := by simp [scaled,mul_comm]
    rw [hh, bit_cast _ j.isLt, Nat.testBit_mul_two_pow]; rfl
  simp only [Slice.get]
  split
  next h => exact ⟨(⟨_,h.2⟩ : Fin a),rfl,fun z => by simpa [h.1] using he z⟩
  next h =>
    intro z
    by_cases hj : p-d ≤ j.val
    · simpa [hj,bit_high z (by omega : a ≤ j.val-(p-d))] using he z
    · simpa [hj] using he z

theorem Projects.high (x : Span) (b q p : ℕ) :
    Projects (word x q) (fun z => ((Blocks.top b z).val : Word p))
      (Slice.get ⟨x.drop (q-b),min b q,0⟩) := by
  intro j
  simp only [Slice.get, Nat.zero_le, Nat.sub_zero, true_and]
  split
  next h =>
    refine ⟨(⟨j.val+(q-b),by omega⟩ : Fin q),by simp [Nat.add_comm],fun z => ?_⟩
    dsimp only
    rw [bit_cast _ j.isLt]
    simp [Blocks.top_val, Nat.testBit_div_two_pow, bit]
  next h =>
    intro z
    dsimp only
    rw [bit_cast _ j.isLt]
    exact bit_high (Blocks.top b z) (le_of_not_gt h)

theorem Projects.left {x : Frame A} {f : A → Word p} {s : ℕ → Source}
    (h : Projects x f s) (y : Frame B) : Projects (pair x y) (fun z => f z.1) s := by
  intro j
  have hh := h j
  cases h' : s j with
  | lit b => rw [h'] at hh; exact fun a => hh a.1
  | wire w =>
    rw [h'] at hh
    obtain ⟨i,hi,hu⟩ := hh
    exact ⟨.inl i,hi,fun a => hu a.1⟩

theorem Projects.right {x : Frame A} {f : A → Word p} {s : ℕ → Source}
    (h : Projects x f s) (y : Frame B) : Projects (pair y x) (fun z => f z.2) s := by
  intro j
  have hh := h j
  cases he : s j with
  | lit b => rw [he] at hh; exact fun a => hh a.2
  | wire w =>
    rw [he] at hh
    obtain ⟨i,hi,hu⟩ := hh
    exact ⟨.inr i,hi,fun a => hu a.2⟩

variable [Fintype A] [DecidableEq A] {x : Frame A} {f : A → Word p} {s : ℕ → Source}

theorem load_correct {g : A → Bool} {v : Source} (h : Reads x g v) (y : Wire) :
    Rev S (pair x (one y)) (fun z => (z.1,z.2 ^^ g z.1)) (load v y) := by
  cases v with
  | lit b =>
    simp only [Reads] at h
    cases b
    · apply Rev.skip.change; intro z; simp [h]
    · apply ((Rev.flip y).right x).change; intro z; simp [h]
  | wire w =>
    obtain ⟨i,rfl,hi⟩ := h
    have hcirc := ((((Rev.cx (S := S) (x i) y).left (except x i)).view
        (View.swapLast _ _ _))).view ((View.single x i).prod (View.refl (one y)))
    apply hcirc.change
    rintro ⟨z,t⟩
    change ((singleOut i).symm ((singleOut i z).1,(singleOut i z).2),t ^^ atBit z i) =
      (z,t ^^ g z)
    rw [Prod.mk.eta, Equiv.symm_apply_apply, hi]

theorem copy_bit_correct (h : Projects x f s) (y : Span) (j : Fin p) :
    Rev S (pair x (word y p)) (fun z => (z.1,xorSubset {j} z.2 (f z.1)))
      (load (s j) (y.get j)) := by
  have hcirc := ((load_correct (S := S) (h j) (y.get j)).left _).view
    (((View.refl x).prod (View.single (word y p) j)).trans (View.assoc _ _ _).symm)
  apply hcirc.change
  rintro ⟨a,b⟩
  change Pos (Word p) at j
  change (a,(singleOut j).symm (atBit b j ^^ atBit (f a) j,(singleOut j b).2)) =
    (a,xorSubset {j} b (f a))
  congr 1
  apply (singleOut j).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp
  · funext i; simp [i.property]

theorem copy_list_correct (h : Projects x f s) (y : Span) (l : List (Fin p)) (hl : l.Nodup) :
    Rev S (pair x (word y p)) (fun z => (z.1,xorSubset l.toFinset z.2 (f z.1)))
      (l.flatMap fun i : Fin p => load (s i) (y.get i)) := by
  induction l with
  | nil =>
    apply Rev.skip.change
    exact fun z => Prod.ext rfl (bit_ext fun _ => by simp)
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    apply ((copy_bit_correct h y j).seq (ih hl)).change
    rintro ⟨a,b⟩
    refine Prod.ext rfl (bit_ext fun i => ?_)
    by_cases hi : i = j
    · subst i; simp [hj]
    · simp [hi]

theorem copy_correct (h : Projects x f s) (y : Span) :
    Rev S (pair x (word y p)) (fun z => (z.1,xorSubset univ z.2 (f z.1))) (copy p s y) := by
  have he : (List.finRange p).toFinset = univ := by ext; simp
  exact he ▸ copy_list_correct h y _ (List.nodup_finRange p)

theorem copy_budget (p : ℕ) (s : ℕ → Source) (y : Span) : Budget P p (copy p s y) := by
  have hh (i : Fin p) (_ : i ∈ List.finRange p) : Budget P 1 (load (s i) (y.get i)) := by
    cases s i with
    | lit b =>
      cases b
      · exact Budget.nil.enlarge (by decide)
      · exact Budget.single (Nat.zero_le _)
    | wire => exact Budget.single (Nat.zero_le _)
  simpa only [copy,List.length_finRange,Nat.mul_one] using Budget.loop hh

end LinearQFT.Assembly
