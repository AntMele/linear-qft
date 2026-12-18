import LinearQFT.Control.Prepare

/-!
Only the two finite transition tables and a fixed tuple of integers
are retained from the explicit graph family. No sequence of graph
sizes or of precomputed neighborhoods is stored in the program.
-/

namespace LinearQFT.Control
open BitMachine DecodeRAM Decoder

structure GraphProgram where
  dimensions : Machine
  neighbor : Machine
  C : ℕ
  degree : ℕ
  d : ℕ
  D : ℕ
  first : ℕ
  ratio : ℕ

namespace GraphProgram

variable (P : GraphProgram)

def limit (t : ℕ) := P.first + P.ratio*t

def ask (i H : ℕ) :=
  P.dimensions.readResult (arguments i 0 0 0) (polyCost P.C P.degree H)

def scan (t H : ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | k+1,i => if t ≤ 4*(P.ask i H).1 then i else scan t H k (i+1)

def select (t : ℕ) := P.scan t (P.limit t) t 0

def size (t : ℕ) := (P.ask (P.select t) (P.limit t)).1

def source (i h r : ℕ) : Mem
  | .source => fun v k => if v < h ∧ k < P.d then
      (P.neighbor.readResult (arguments i h v k) (polyCost P.C P.degree h)).1 else 0
  | .sourceRows => fun _ _ => r
  | _ => fun _ _ => 0

def table (t : ℕ) :=
  let i := P.select t
  let z := P.ask i (P.limit t)
  build.exec (shape (4*z.1) z.1 1 P.d P.D) (fun _ => 0) (P.source i z.1 z.2)

def query (H : ℕ) :=
  let overhead := bits (P.first + P.ratio + 2) + bits P.d + 2
  (1024*(P.degree+1)) * (polyCost P.C P.degree H + bits (H+2) + overhead)^2

def time (t : ℕ) :=
  let h := P.size t
  (t + 1 + h*P.d) * P.query (P.limit t) + build.bitOps (shape (4*h) h 1 P.d P.D)

variable {A : Family} (E : Explicit A)

def fromFamily : GraphProgram :=
  ⟨E.dimensions,E.neighbor,E.C,E.degree,A.d,A.D,A.batch 0,A.ratio⟩

theorem scan_eq (t H k i : ℕ) :
    (fromFamily E).scan t H k i = E.scanIndex t H k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [scan,Explicit.scanIndex,ih]; rfl

theorem select_eq (t : ℕ) : (fromFamily E).select t = E.find t :=
  scan_eq E t (Explicit.upper A t) _ _

theorem size_eq (t : ℕ) : (fromFamily E).size t = A.size (A.pick t) := by
  have he : A.size (A.pick t) ≤ Explicit.upper A t := by
    have := A.pick_upper t
    unfold Explicit.upper
    unfold Family.batch at *
    omega
  rw [size,select_eq,E.find_correct]
  exact congrArg Prod.fst (E.dimensions_correct he)

theorem table_eq (t : ℕ) : (fromFamily E).table t = E.tables t := by
  rw [table,select_eq]
  rfl

theorem time_eq (t : ℕ) : (fromFamily E).time t = E.graphTime t := by
  simp only [time,size_eq]
  rfl

end GraphProgram
end LinearQFT.Control
