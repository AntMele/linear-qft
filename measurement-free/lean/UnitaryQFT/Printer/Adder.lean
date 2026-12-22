import UnitaryQFT.Printer.Fixed
import UnitaryQFT.Wired.Add

/-! Each gate of the adder can be placed directly from the bit position and the addresses of its neighbouring bits. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}

open LinearQFT.Resource Ripple

theorem fastIncoming {j : ∀ i, Fin (m i)} (u : Fast S j) :
    Fast S (fun i => incoming (j i)) := by
  apply Fast.branch (P:=fun i => (j i).val = 0) (u.val.eq (FastNat.const S 0))
  · intro T r l t
    simp only [incoming,t,dif_pos]
    exact (Fast.trivial T).inr _
  · intro T r l t
    simp only [incoming,t]
    exact ((Fast.byValue ((u.pull l).val.sub (FastNat.const T 1))).inl _).inl _

theorem fastPositions {j : ∀ i, Fin (m i)} (u : Fast S j) :
    Map S (fun i => positions (j i)) := by
  have he (i : S) : positions (j i) =
      (Sum.elim (Sum.elim (fun _ => Sum.inl (Sum.inl (j i))) (fun _ => Sum.inl (Sum.inr (j i))))
        (fun _ => incoming (j i))) := by
    funext x
    rcases x with ((_|_)|_) <;> rfl
  simp only [he]
  exact (Map.elim (Map.const (fun _ => Unit) ((u.inl _).inl _))
    (Map.const (fun _ => Unit) ((u.inr _).inl _))).elim
      (Map.const (fun _ => Unit) (fastIncoming u))

theorem Placed.digit {p : ∀ i, Place (Pair (m i) × Bool) (n i) 0}
    {j : ∀ i, Fin (m i)} (v : Placed S p) (u : Fast S j) :
    Placed S (fun i => Ripple.digit (p i) (j i)) :=
  ⟨(fastPositions u).thenMap v.data,v.aux⟩

namespace Generates
theorem rise (S : Frame) : Generates S (fun _ => 39) (fun _ => up) := by
  unfold up Ripple.first second majStep
  exact ((toggle (Fast.constant S Ripple.x) (Fast.constant S Ripple.y) _).seq
    (toggle (Fast.constant S Ripple.x) (Fast.constant S Ripple.z) _)).seq
    (double (Fast.constant S Ripple.y) (Fast.constant S Ripple.z) (Fast.constant S Ripple.x) _ _ _)

theorem fall (S : Frame) : Generates S (fun _ => 39) (fun _ => down) := by
  unfold down majStep second last
  exact ((double (Fast.constant S Ripple.y) (Fast.constant S Ripple.z) (Fast.constant S Ripple.x)
    _ _ _).seq (toggle (Fast.constant S Ripple.x) (Fast.constant S Ripple.z) _)).seq
    (toggle (Fast.constant S Ripple.z) (Fast.constant S Ripple.y) _)

theorem ripple (v : FastNat S m) :
    Generates S (fun i => 78*m i) (fun i => Ripple.scan (m i)) := by
  refine ⟨FastNat.const S 0,?_,?_⟩
  · intro i n k p q e he
    dsimp only [Ripple.scan]
    rw [List.map_append]
    congr 1
    · apply map_chunks
      intro j
      exact (rise S).natural i ⟨fun l => he.data (positions j l),he.aux⟩
    · apply map_chunks
      intro j
      exact (fall S).natural i ⟨fun l => he.data (positions j l),he.aux⟩
  · intro T r h k p hp
    dsimp only [Ripple.scan]
    refine Lists.mono (Lists.append ((Lists.range (v.pull h)).flatMap (FastNat.const T 39) ?_)
      ((Lists.range (v.pull h)).reverse.flatMap (FastNat.const T 39) ?_)) (fun i => by omega)
    · intro U q l j hj
      exact (rise U).emit (Along.id U) ((hp.pull l).digit hj)
    · intro U q l j hj
      exact (fall U).emit (Along.id U) ((hp.pull l).digit hj)

theorem add (v : FastNat S m) :
    Generates S (fun i => 78*m i) (fun i => Wired.add (m i)) :=
  (ripple v).hide (orderBool S) (FastNat.const S 1)

theorem subtract (v : FastNat S m) :
    Generates S (fun i => 546*m i) (fun i => Wired.subtract (m i)) :=
  (add v).adj.mono (fun _ => by omega)
end Generates

end UnitaryQFT.Preprocessing.Wired.Printer
