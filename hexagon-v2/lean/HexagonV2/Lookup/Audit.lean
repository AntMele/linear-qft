import HexagonV2.Lookup.Trace

/-!
# Which bits a verified sort fixes

Each layer reports a sparse table. Adjacent checks determine all
reported tables, and each supplies exactly one description on its
marked bits. Empty tables leave every guess bit unrestricted.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Trial (G : Guess A n u c) (m : ℕ) := Fin (m+1) → G.Coins

abbrev Report (G : Guess A n u c) (m : ℕ) :=
  States A n m × (Fin (m+1) → Bool) × Trial G m

def expand (G : Guess A n u c) (m : ℕ) (z : Bool × Trial G m) : Report G m :=
  let v := fun i => G.run (z.1,z.2 i)
  (fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2)

def judge (G : Guess A n u c) (ls : Layers A n b)
    (z : Table A n × Report G ls.length) : Table A n × Bool × Trial G ls.length :=
  let t := z.2.1
  let ok := decide (advance ls (z.1,t) = t) && decide (z.2.2.1 = fun _ => true)
  (t (Fin.last ls.length), ok, z.2.2.2)

def audit (G : Guess A n u c) (ls : Layers A n b)
    (z : Table A n × Trial G ls.length) : Table A n × Bool × Trial G ls.length :=
  judge G ls (trim z.1,expand G _ (busy z.1,z.2))

def transcript (G : Guess A n u c) (ls : Layers A n b)
    (x : Table A n) : Trial G ls.length :=
  fun i => G.expected (trace ls (trim x) i)

def pins (G : Guess A n u c) (ls : Layers A n b)
    (x : Table A n) : Trial G ls.length :=
  fun i => G.mask (trace ls (trim x) i)

omit [Fintype A] in
theorem pins_fixed (G : Guess A n u c) (ls : Layers A n b)
    (x y : Table A n) (h : Same x y) : pins G ls x = pins G ls y :=
  funext fun i => G.fixed _ _ (execute_same (ls.take i.val) _ _ h.trimmed)

omit [Fintype A] in
theorem trace_ready (ls : Layers A n b) (x : Table A n) (i : Fin (ls.length+1)) :
    busy (trace ls (trim x) i) = busy x ∧ Canonical (trace ls (trim x) i) :=
  ⟨(busy_perm (trace_perm ls (trim x) i)).trans (busy_trim x), (trim_canonical x).perm (trace_perm _ _ _)⟩

omit [Fintype A] in
theorem expand_ok (G : Guess A n u c) (ls : Layers A n b) (x : Table A n)
    (r : Trial G ls.length) (h : Fits (pins G ls x) (transcript G ls x) r) :
    expand G _ (busy x,r) = (trace ls (trim x),fun _ => true,pins G ls x) := by
  have he (i : Fin (ls.length+1)) :
      G.run (busy x, r i) = (trace ls (trim x) i,true,G.mask (trace ls (trim x) i)) := by
    obtain ⟨hb,hc⟩ := trace_ready ls x i
    rw [← hb]
    exact G.correct _ _ hc (fits_array.mp h i)
  simp only [expand,he]
  rfl

omit [Fintype A] in
theorem audit_complete (G : Guess A n u c) (ls : Layers A n b)
    (x : Table A n) (r : Trial G ls.length)
    (h : Fits (pins G ls x) (transcript G ls x) r) :
    audit G ls (x,r) = (execute ls (trim x),true,pins G ls x) := by
  simp only [audit,expand_ok G ls x r h,judge,trace_last,trace_iff,decide_true,
    Bool.and_true]

omit [Fintype A] in
theorem audit_valid (G : Guess A n u c) (ls : Layers A n b)
    (x : Table A n) (r : Trial G ls.length) :
    (audit G ls (x,r)).2.1 = true ↔ Fits (pins G ls x) (transcript G ls x) r := by
  constructor
  · intro h
    simp only [audit,judge,Bool.and_eq_true,decide_eq_true_eq,trace_iff] at h
    apply fits_array.mpr
    intro i
    have hg : (G.run (busy x, r i)).1 = trace ls (trim x) i := congrFun h.1 i
    have hv : (G.run (busy x, r i)).2.1 = true := congrFun h.2 i
    obtain ⟨hb,hc⟩ := trace_ready ls x i
    rw [← hb] at hg hv
    exact G.valid _ _ hc hg hv
  · intro h
    rw [audit_complete G ls x r h]

end HexagonV2.Lookup
