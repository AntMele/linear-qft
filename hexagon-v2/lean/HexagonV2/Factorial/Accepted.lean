import HexagonV2.Factorial.Coverage
import HexagonV2.Factorial.Trial

/-!
# Local checks and the conditions on each group

At an increment of the absolute position there are two cases. Within
one rank we use the local pair check. At a row boundary we use precisely
one comparison of endpoints.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open HexagonV2.Transport
variable {H : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def row (j J : Counts g p) (i : Fin g) (r : Word p) (z : Draws p H) : Row p H :=
  ((j i, J i, r), z)

def works (j J : Counts g p) (addr : Labels g n p) (z : Fin n → Draws p H) : Prop :=
  (∀ t r i, addr t = some (r,i) → localOK (row j J i r (z t))) ∧
  ∀ t v r s i, addr t = some (r,i) → addr v = some (s,i) → r.val + 1 = s.val →
    bridgeOK (row j J i r (z t), row j J i s (z v))

def Every (u : Counts g p) (addr : Labels g n p) (P : Fin g → Fin n × Fin H → Prop) : Prop :=
  ∀ t r i, addr t = some (r,i) → ∀ a : Fin H, r.val*H + a.val < (u i).val → P i (t,a)

def Consecutive (u : Counts g p) (addr : Labels g n p)
    (P : Fin n × Fin H → Fin n × Fin H → Prop) : Prop :=
  ∀ t v r s i, addr t = some (r,i) → addr v = some (s,i) → ∀ a b : Fin H,
    r.val*H + a.val + 1 = s.val*H + b.val → s.val*H + b.val < (u i).val → P (t,a) (v,b)

theorem every_iff (C : Coverage H u addr) (P : Fin g → Fin n × Fin H → Prop) :
    Every u addr P ↔ ∀ i a, P i (C.read i a) := by
  constructor
  · intro h i a
    obtain ⟨r, hr, ha⟩ := C.sound i a
    exact h _ _ _ hr _ (ha.trans_lt a.isLt)
  · intro h t r i ht a ha
    simpa only [C.unique i ⟨_,ha⟩ r t a ht rfl] using h i ⟨_,ha⟩

theorem consecutive_iff (C : Coverage H u addr) (P : Fin n × Fin H → Fin n × Fin H → Prop) :
    Consecutive u addr P ↔ ∀ i (a b : Fin (u i).val), a.val + 1 = b.val →
        P (C.read i a) (C.read i b) := by
  constructor
  · intro h i a b hab
    obtain ⟨r, hr, ha⟩ := C.sound i a
    obtain ⟨s, hs, hb⟩ := C.sound i b
    exact h _ _ _ _ _ hr hs _ _ (by rw [ha,hb,hab]) (hb.trans_lt b.isLt)
  · intro h t v r s i ht hv a b he hb
    have ha : r.val*H+a.val < (u i).val := by omega
    simpa only [C.unique i ⟨_,ha⟩ r t a ht rfl, C.unique i ⟨_,hb⟩ s v b hv rfl]
      using h i ⟨_,ha⟩ ⟨_,hb⟩ he

theorem fin_strict {f : Fin k → ℕ} :
    (∀ a b : Fin k, a.val + 1 = b.val → f a < f b) ↔ StrictMono f := by
  cases k with
  | zero => simp [StrictMono]
  | succ k =>
    rw [Fin.strictMono_iff_lt_succ]
    constructor
    · exact fun h i => h i.castSucc i.succ rfl
    · intro h a b hab
      let i : Fin k := ⟨a.val,by omega⟩
      rw [show a = i.castSucc from Fin.ext rfl, show b = i.succ from Fin.ext hab.symm]
      exact h i

theorem fin_weak {f : Fin k → ℕ} :
    (∀ a b : Fin k, a.val + 1 = b.val → f a ≤ f b) ↔ Monotone f := by
  cases k with
  | zero => simp [Monotone]
  | succ k =>
    rw [Fin.monotone_iff_le_succ]
    constructor
    · exact fun h i => h i.castSucc i.succ rfl
    · intro h a b hab
      let i : Fin k := ⟨a.val,by omega⟩
      rw [show a = i.castSucc from Fin.ext rfl, show b = i.succ from Fin.ext hab.symm]
      exact h i

def keyAt (z : Fin n → Draws p H) (q : Fin n × Fin H) := (z q.1).1 q.2
def thresholdAt (z : Fin n → Draws p H) (q : Fin n × Fin H) := (z q.1).2.1 q.2
def drawAt (z : Fin n → Draws p H) (q : Fin n × Fin H) := (z q.1).2.2 q.2

private theorem next_pair (hc : Requested d addr) {z : Fin n → Draws p H}
    (hw : works j J addr z) {t v : Fin n} {r s : Word p} {i : Fin g} {a b : Fin H}
    (ht : addr t = some (r,i)) (hv : addr v = some (s,i))
    (he : r.val*H + a.val + 1 = s.val*H + b.val) :
    (s.val*H + b.val < (j i).val → (keyAt z (t,a)).val < (keyAt z (v,b)).val) ∧
    (s.val*H + b.val < (J i).val → (thresholdAt z (t,a)).val ≤ (thresholdAt z (v,b)).val) := by
  rcases next_index he with ⟨rfl,hab⟩ | ⟨hrs,ha,hb⟩
  · obtain rfl := unique_label hc ht hv
    exact (hw.1 _ _ _ ht).2 a b hab
  · exact hw.2 _ _ _ _ _ ht hv hrs a b ha hb

theorem works_checks (hc : Requested d addr) (j J : Counts g p) (z : Fin n → Draws p H) :
    works j J addr z ↔
      Consecutive j addr (fun a b => (keyAt z a).val < (keyAt z b).val) ∧
      Consecutive J addr (fun a b => (thresholdAt z a).val ≤ (thresholdAt z b).val) ∧
      Every J addr (fun i a => (thresholdAt z a).val < (j i).val ∧
        (drawAt z a).val < (thresholdAt z a).val) := by
  constructor
  · intro hw
    refine ⟨fun _ _ _ _ _ ht hv _ _ he => (next_pair hc hw ht hv he).1,
      fun _ _ _ _ _ ht hv _ _ he => (next_pair hc hw ht hv he).2,
      fun _ _ _ ht => (hw.1 _ _ _ ht).1⟩
  · rintro ⟨hk,hs,hz⟩
    constructor
    · intro t r i ht
      refine ⟨hz t r i ht, ?_⟩
      intro a b hab
      have he : r.val*H + a.val + 1 = r.val*H + b.val := by omega
      exact ⟨hk _ _ _ _ _ ht ht a b he, hs _ _ _ _ _ ht ht a b he⟩
    · intro t v r s i ht hv hrs a b ha hb
      have he : r.val*H + a.val + 1 = s.val*H + b.val := by
        rw [← hrs, Nat.succ_mul, hb]
        omega
      exact ⟨hk _ _ _ _ _ ht hv a b he, hs _ _ _ _ _ ht hv a b he⟩

theorem works_iff (hc : Requested d addr) (K : Coverage H j addr) (F : Coverage H J addr)
    (z : Fin n → Draws p H) :
    works j J addr z ↔
      (∀ i, StrictMono (fun a => (keyAt z (K.read i a)).val)) ∧
      ∀ i, valid (j i).val (fun a => thresholdAt z (F.read i a)) ∧
        passes (fun a => thresholdAt z (F.read i a)) (fun a => drawAt z (F.read i a)) := by
  rw [works_checks hc, consecutive_iff K, consecutive_iff F, every_iff F]
  simp only [← fin_strict, ← fin_weak, valid, passes, forall_and, and_assoc]

end HexagonV2.Factorial
