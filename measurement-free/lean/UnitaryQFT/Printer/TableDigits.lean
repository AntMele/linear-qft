import UnitaryQFT.Printer.LookupRows

/-! Combining the two tables and discarding answers to out-of-range requests. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}
open Digits
variable {t : S → Digits.Data} {b₀ : S → ℕ}

def DigitAccess (S : Frame) (t : S → Digits.Data) (p a b : S → ℕ) :=
  Map S (fun i (x : Fin (2^(3+(a i+b i)))) => tableBit (t i) (p i) (a i) (b i) (asWord x))

theorem DigitAccess.pull (u : DigitAccess S t p a b) (l : Along T S r) :
    DigitAccess T (t ∘ r) (p ∘ r) (a ∘ r) (b ∘ r) := Map.pull u l

theorem DigitAccess.supplied (u : DigitAccess S t p a b) (m : S → ℕ)
    (fa : FastNat S a) (ta : Tiny S a) (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => Digits.supplied (m i) (p i) _ (tableBit (t i) (p i) (a i) (b i))) := by
  unfold Codes Digits.supplied
  apply Plans.fromRead (orderWord _) ((fa.tagWidth fb).two (ta.tagWidth tb))
  exact ⟨fun l _ x => (Map.on u l x).inl _⟩

theorem DigitAccess.supply (u : DigitAccess S t p s w) (v : DigitAccess S t p a a)
    (fm : FastNat S m) (fp : FastNat S p)
    (fs : FastNat S s) (ts : Tiny S s) (fw : FastNat S w) (tw : Tiny S w)
    (fa : FastNat S a) (ta : Tiny S a) :
    Codes S (fun i => Digits.supply (t i) (m i) (p i) (s i) (w i) (a i)) := by
  have E := (Codes.marked fm fp fa ta).both (Codes.addresses fm fp fs fw)
  exact ((u.supplied m fs ts fw tw).plan.pair E.plan).pair
    ((v.supplied m fa ta fa ta).plan.pair (Codes.addresses fm fp fa fa).plan)

theorem HasGraph.table (l : HasGraph S c.net.reader)
    (u : DigitAccess S t p s w) (v : DigitAccess S t p a a)
    (fm : FastNat S m) (fp : FastNat S p)
    (fs : FastNat S s) (ts : Tiny S s) (fw : FastNat S w) (tw : Tiny S w)
    (fa : FastNat S a) (ta : Tiny S a) (fk : FastNat S k)
    (hs : ∀ i, p i = s i + w i)
    (h : ∀ i, Select.Ready c (m i) (3+(s i+w i)) (3+(a i+a i)) (k i)) :
    Codes S (fun i => Digits.linear c (t i) (m i) (p i) (s i) (w i) (a i) (k i)
      (hs i) (h i)) := by
  have F := fs.tagWidth fw
  have G := fa.tagWidth fa
  have P := F.two (ts.tagWidth tw)
  have D := G.two (ta.tagWidth ta)
  have E := P.add (fm.add (fm.mul F))
  have J := (Order.long fm F (ts.tagWidth tw)).join (Order.inputOrder D m G) E
  have Q := l.sampler (c:=c) fm F (ts.tagWidth tw) G (ta.tagWidth ta) fk h
  have R := (u.supply v fm fp fs ts fw tw fa ta).thenDo Q J (E.add (D.add (fm.mul G)))
  unfold Digits.linear Digits.program
  apply Codes.weaken
  exact ((Codes.valid fm fp fs ts fw tw).both R).thenDo (Codes.keep fm)
    ((Order.flags fm).join (Order.flags fm) fm) (fm.add fm)

end UnitaryQFT.Preprocessing.Wired.Printer
