import HexagonV2.Physical.Select

/-!
# Relabeling the controls and grouping two successive controls
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Twice (select select_entry reorder reorder_entry)
variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {F G : A → Sq B}

namespace Chosen

theorem ignoreLeft (hf : Chosen F g d) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Chosen (fun x : C × A => F x.2) g d := by
  unfold Chosen at *
  convert (hf.right C).view (Wiring.assoc C A B) using 1
  ext ⟨⟨u,x⟩,i⟩ ⟨⟨v,y⟩,j⟩
  change _ = onRight C (select F) (u,x,i) (v,y,j)
  by_cases e : u=v <;> simp [onRight_apply,select_entry,e]

theorem ignoreRight (hf : Chosen F g d) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Chosen (fun x : A × C => F x.1) g d := by
  unfold Chosen at *
  convert (hf.left C).view (Wiring.swapLast A C B) using 1
  ext ⟨⟨x,u⟩,i⟩ ⟨⟨y,v⟩,j⟩
  change _ = onLeft (select F) C ((x,i),u) ((y,j),v)
  by_cases e : u=v <;> simp [onLeft_apply,select_entry,e]

theorem control {e : C ≃ A} (hf : Chosen F g d) (he : Wiring e) :
    Chosen (fun x => F (e x)) g d := by
  unfold Chosen at *
  convert hf.view (he.prod (Wiring.refl B)) using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  change _ = select F (e x,i) (e y,j)
  simp [select_entry]

theorem nest {F : A × C → Sq B} (hf : Chosen F g d) :
    Chosen (fun x => select (fun y => F (x,y))) g d := by
  unfold Chosen at *
  convert hf.view (Wiring.assoc A C B).symm using 1
  ext ⟨x,u,i⟩ ⟨y,v,j⟩
  change _ = select F ((x,u),i) ((y,v),j)
  by_cases e : x=y <;> simp [select_entry,e]

theorem flags {f : A → B → Bool}
    (h : Computes (fun z : A × B => !f z.1 z.2) g d) :
    Chosen (fun x => perm (HexagonV2.Checks.mark (f x))) (18*g) (8*d+9) := by
  apply classicalOp (f:=fun x => HexagonV2.Checks.mark (f x))
  exact (h.flag.view (Wiring.assoc A B Bool).symm).change (fun _ => rfl)

theorem flagBlock {f : A → B → Bool} (h : Computes (fun z : A × B => !f z.1 z.2) g d)
    {V : Sq B} (hk : Builds V a b) :
    Chosen (fun x => HexagonV2.Checks.flagged (f x) V)
      (a+(18*g+7*a)) (b+(8*d+9+7*b)) := by
  have ht := fixed A (hk.left Bool)
  exact ht.seq ((flags (f:=f) h).seq ht.adj)

end Chosen
end HexagonV2.Physical
