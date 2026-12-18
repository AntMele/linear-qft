import LinearQFT.Assembly.Choi
import LinearQFT.Circuit.Network

/-! Addressed arrays of Fourier resources. -/

namespace LinearQFT.Assembly
open Circuit Resource Factory

abbrev Cell := Span × Span
abbrev Row := ℕ → Cell

def cell (a : Cell) (p : ℕ) := words a.1 a.2 p
def group (a : Row) (p m : ℕ) : Frame (Wires p m) :=
  array fun i : Fin m => cell (a i) p

def series (m : ℕ) (g : ℕ → Tape) := (List.finRange m).flatMap (fun i : Fin m => g i)

def exactGroup (a : Row) (p m : ℕ) : Tape :=
  series m fun i => rawTape (a i).1 (a i).2 p p

variable {p m P : ℕ} {S : Set Wire}

def newGroup (a : Row) (w : ℕ) (z : Wires p m) :=
  (List.finRange m).flatMap fun i : Fin m => freshTape (a i).1 (a i).2 w (z i)

def fixGroup (a : Row) (l : Batch p m) :=
  (List.finRange m).flatMap fun i : Fin m => repair (a i).2 (l i)

def swapWords (x y : Span) (p : ℕ) : Tape :=
  copy p (Slice.get ⟨x,p,0⟩) y ++ copy p (Slice.get ⟨y,p,0⟩) x ++ copy p (Slice.get ⟨x,p,0⟩) y

def swapGroup (a : Row) (p m : ℕ) : Tape :=
  series m fun i => swapWords (a i).1 (a i).2 p

theorem swap_words_correct (x y : Span) (p : ℕ) :
    Emit S (words x y p) (perm (Equiv.prodComm _ _)) (swapWords x y p) := by
  have hc := copy_correct (S := S) (Projects.self x p) y
  have hd := (copy_correct (S := S) (Projects.self y p) x).view (View.comm _ _)
  apply ((hc.seq hd).seq hc).permute
  rintro ⟨u,v⟩
  apply Prod.ext <;> apply bit_ext <;> intro i <;>
    simp only [Equiv.prodComm_apply,Equiv.prodComm_symm, Prod.swap_prod_mk,xorSubset_bit,
      Finset.mem_univ,if_true] <;> cases atBit u i <;> cases atBit v i <;> rfl

theorem swap_words_budget (x y : Span) (p : ℕ) : Budget P (3*p) (swapWords x y p) :=
  (((copy_budget (P := P) p _ y).append (copy_budget p _ x)).append
    (copy_budget p _ y)).enlarge (by omega)

theorem exact_group_correct (a : Row) (p m : ℕ) :
    Prepare S (group a p m) (clean p m) (exactGroup a p m) :=
  Prepare.parallel (fun _ => choi p) (fun _ => choi_correct _ _ _)

theorem new_group_correct (h : Arithmetic S p) (a : Row) (w : ℕ) (z : Wires p m) :
    Prepare S (group a p m) (fresh w z) (newGroup a w z) :=
  Prepare.parallel _ (fun i => fresh_correct h _ _ w (z i))

theorem fix_group_correct (h : Arithmetic S p) (a : Row) (l : Batch p m) :
    Emit S (group a p m) (Factory.repair l) (fixGroup a l) :=
  Emit.parallel _ (fun i => repair_correct h _ _ (l i))

theorem swap_group_correct (a : Row) (p m : ℕ) :
    Emit S (group a p m) (exchange p m) (swapGroup a p m) :=
  Emit.parallel _ (fun _ => swap_words_correct _ _ p)

theorem exact_group_budget (a : Row) (m : ℕ) (hp : p+1 ≤ P) :
    Budget P (m*((5*p+2)*p)) (exactGroup a p m) :=
  Budget.parallel fun _ => raw_budget _ _ hp p

theorem new_group_budget (a : Row) (w : ℕ) (z : Wires p m) (hp : p+1 ≤ P) (h3 : 3 ≤ P)
    (h1 : 0 < p) : Budget P (m*((5*w+96)*p)) (newGroup a w z) :=
  Budget.parallel fun i => fresh_budget _ _ hp h3 h1 w (z i)

theorem fix_group_budget (a : Row) (l : Batch p m) (hp : p ≤ P) (h3 : 3 ≤ P) :
    Budget P (m*(46*p+1)) (fixGroup a l) :=
  Budget.parallel fun i => repair_budget _ (l i) hp h3

theorem swap_group_budget (a : Row) (p m : ℕ) :
    Budget P (m*(3*(p+p))) (swapGroup a p m) :=
  Budget.parallel fun _ => (swap_words_budget _ _ p).enlarge (by omega)

end LinearQFT.Assembly
