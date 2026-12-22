import HexagonV2.Transport.Transfer
import HexagonV2.Transport.Labels

/-!
# The unique routes and their payloads

A port is checked whenever its source is charged. An uncharged source
carries the all-zero word. Hence all guesses at uncharged sources give
the same output, even when they collide with occupied destinations.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

structure Board (m n k d b : ℕ) where
  port : Ports m n d
  thin : Thin port b
  covers : ∀ x : Marks m, (support x).card ≤ 2^k → ∀ i, x i = true →
    ∃ l, paths port (k+1) x (i,l) = true

namespace Board
variable (G : Board m n k d b) (x : Marks m)

def link (j : Fin n) : Option (Fin m) :=
  if h : ∃ e, paths G.port (k+1) x e = true ∧ G.port e.1 e.2 = j then
    some h.choose.1 else none

theorem linked (j : Fin n) (i : Fin m) :
    G.link x j = some i ↔ ∃ l, paths G.port (k+1) x (i,l) = true ∧ G.port i l = j := by
  constructor
  · intro he
    unfold link at he
    split at he
    · rename_i h
      rw [← Option.some.inj he]
      exact ⟨_,h.choose_spec⟩
    · contradiction
  · rintro ⟨l,hl,rfl⟩
    unfold link
    split
    · rename_i h
      exact congrArg some (congrArg Prod.fst (receiver h.choose_spec.1 hl h.choose_spec.2))
    · rename_i h
      exact (h ⟨(i,l),hl,rfl⟩).elim

theorem source_of_link {j : Fin n} {i : Fin m} (h : G.link x j = some i) : x i = true := by
  obtain ⟨l,hl,_⟩ := (G.linked x j i).mp h
  exact source hl

theorem same {j j' : Fin n} {i : Fin m} (h : G.link x j = some i)
    (h' : G.link x j' = some i) : j = j' := by
  obtain ⟨l,hl,rfl⟩ := (G.linked x j i).mp h
  obtain ⟨l',hl',rfl⟩ := (G.linked x j' i).mp h'
  exact congrArg (fun e => G.port e.1 e.2) (sender hl hl' rfl)

theorem packed (hx : (support x).card ≤ 2^k) : Packed x (G.link x) := by
  intro T _ f
  let S := univ.filter (fun j => (G.link x j).isSome = true)
  let src (j : Fin n) (h : j ∈ S) := (G.link x j).get (mem_filter.mp h).2
  have he (j) (hj : j ∈ S) : G.link x j = some (src j hj) := (Option.some_get _).symm
  trans ∑ j ∈ S, ((G.link x j).map f).getD 0
  · rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    cases e : G.link x j <;> simp
  rw [← sum_filter]
  refine sum_bij src ?_ ?_ ?_ ?_
  · intro j hj
    exact (active ..).mpr (G.source_of_link x (he j hj))
  · intro j hj j' hj' heq
    exact G.same x (he j hj) ((he j' hj').trans (congrArg some heq.symm))
  · intro i hi
    obtain ⟨l,hl⟩ := G.covers x hx i ((active ..).mp hi)
    have h := (G.linked x (G.port i l) i).mpr ⟨l,hl,rfl⟩
    have hh : G.port i l ∈ S := by simp [S,h]
    exact ⟨_,hh,Option.some.inj ((he _ hh).symm.trans h)⟩
  · intro j hj
    rw [he j hj]
    rfl

end Board

def charge (d : ℕ) (x : Marks m) : Pins m d := fun i _ => x i

theorem charge_price (d : ℕ) (x : Marks m) :
    price (charge d x) = d * (support x).card := by
  simp only [charge,price_array,price_bool]
  simp [support,← sum_filter,mul_comm]

theorem charge_fits {x : Marks m} {a z : Pins m d} :
    Fits (charge d x) a z ↔ ∀ i, x i = true → ∀ l, z i l = a i l := by
  simp only [charge,fits_array,fits_bool]
  exact ⟨fun h i hi l => h i l hi, fun h i l hi => h i hi l⟩

omit [Fintype A] [DecidableEq A] in
theorem Board.transfer (G : Board m n k d b) (x v : Marks m) (y : Fin m → A)
    (z : Pins m d) (hy : ∀ i, v i = false → y i = zeros A)
    (hz : Fits (charge d v) (wires G.port (k+1) x) z) :
    transmit G.port (y,fun _ => z) = (rows (G.link x) y).2 := by
  have he (i) (t : Pos A) (hi : atBit (y i) t = true) (l) :
      z i l = paths G.port (k+1) x (i,l) := by
    refine charge_fits.mp hz i ?_ l
    cases h : v i
    · rw [hy i h,at_zero] at hi
      contradiction
    · rfl
  funext j
  apply bit_ext
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [transmit_bit]
  constructor
  · rintro ⟨i,l,hl,hz',hi⟩
    have h := (G.linked x j i).mpr ⟨l,(he i t hi l).symm.trans hz',hl⟩
    simpa [rows,h] using hi
  · intro h
    cases e : G.link x j with
    | none => simp [rows,e] at h
    | some i =>
      have hi : atBit (y i) t = true := by simpa [rows,e] using h
      obtain ⟨l,hp,ha⟩ := (G.linked x j i).mp e
      exact ⟨i,l,ha,(he i t hi l).trans hp,hi⟩

end HexagonV2.Transport
