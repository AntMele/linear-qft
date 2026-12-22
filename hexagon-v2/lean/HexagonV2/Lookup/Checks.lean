import HexagonV2.Lookup.Layout

/-!
# Costs of the parallel checks

Testing equality on a product or array costs linear size in the
register width and logarithmic depth. We use a single such test
to combine the row flags.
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

variable {N H : ℕ}

theorem Cost.all {f : A → I → Bool} (h : Cost N H c f) (s : Scale N H) (ht : Tester t) :
    Cost N H (c+10*(c+1)+(t+70)*(c+5))
      (fun z => decide (f z = fun _ => true)) :=
  (h.fork (Cost.const s _ (fun _ => true) h.width_le)).seq (Cost.eq s ht h.width_le)

theorem Cost.equal {f v : A → B} (h : Cost N H c f) (e : Cost N H b v)
    (s : Scale N H) (ht : Tester t) :
    Cost N H (c+b+(t+70)*(c+5)) (fun z => decide (f z = v z)) :=
  (h.fork e).seq (Cost.eq s ht h.width_le)

theorem Cost.both {f v : A → Bool} (h : Cost N H c f) (e : Cost N H b v)
    (s : Scale N H) (ha : Computes (fun z : Bool × Bool => z.1 && z.2) a a) :
    Cost N H (c+b+a) (fun z => f z && v z) :=
  (h.fork e).seq (Cost.single s ha)

theorem Cost.masked (ht : Mux t) (s : Scale N H) (hw : width A ≤ c*N) :
    Cost N H ((t+20)*(c+5)) (keep (A:=A)) := by
  apply Cost.of_comp (keep_cost ht A)
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := s.gates; rw [add_mul]; omega)
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ (s.clog hw)

theorem testRows_cost :
    ∃ c : ℕ, ∀ {q d n u : ℕ}, Shape q d n u →
      Cost (volume n d u) (u+1) c (testRows (q:=q) (d:=d) (n:=n)) := by
  obtain ⟨t,ht⟩ := threshold_cost
  obtain ⟨a,ha⟩ := gather_cost
  refine ⟨?c,fun {q d n u} h => ?_⟩
  swap
  have he := (Cost.as_cost (ha q d n)).rebase (Shape.large n d u) (Nat.add_le_add_right h.d_le 1)
  exact he.all h.scale ht

theorem strip_cost (h : Shape q d n u) :
    Cost (volume n d u) (u+1) 10
      (fun x : Tagged q (q+1) (Probe d) n => strip ∘ x) := by
  have hh := ((Computes.copy (Bool × Word q)).tensor (Pick.snd (Word (q+1)) (Probe d)).compute)
  have he := (hh.input (Wiring.assoc _ _ _).symm).output (Wiring.assoc _ _ _)
  apply Cost.of_comp (he.rows (Fin n))
  · simp only [Probe,width_prod,width_word,width_bool,Fintype.card_fin]
    have hn := Nat.mul_le_mul_left n (by have := h.short; omega :
      (1+q)*9 + 10*(d+1) ≤ 10*(u+1))
    exact hn.trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Shape.small _ _ _))
  · omega

end HexagonV2.Lookup
