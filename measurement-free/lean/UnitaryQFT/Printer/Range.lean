import UnitaryQFT.Printer.Tape

/-! A range loop creates actual binary indices. The counter updates are charged even if its body produces no gates. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}
variable {l : ∀ i, List (A i)}

theorem map_sum_bound {I : Type} {v : I → ℕ} (a : List I) {n : ℕ}
    (h : ∀ i ∈ a, v i ≤ n) : (a.map v).sum ≤ a.length*n := by
  induction a with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))) (h i (by simp))

theorem scan_bound {I : Type} {v : I → Run} (a : List I) {n b : ℕ}
    (h : ∀ i ∈ a, (v i).cost ≤ n) (t : ∀ i ∈ a, (v i).out.list.length ≤ b) :
    (scan a v).cost ≤ a.length*(1+n+b) := by
  simp only [scan,List.map_map,Function.comp_def]
  exact map_sum_bound _ (fun i hi => Nat.add_le_add (Nat.add_le_add_left (h i hi) 1) (t i hi))

theorem flatMap_one {I J : Type} (l : List I) (f : I → J) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons,ih,List.singleton_append,List.map_cons]

def indices (n : Prog) :=
  Prog.range n (.single (.right .input))

theorem indices_run (M : Bank) (p : Prog) (c : Cell) :
    (indices p |>.run M c).out = encode (List.finRange (p.run M c).out.val) ∧
    (indices p |>.run M c).cost ≤
      (p.run M c).cost + (p.run M c).out.val*5 +
        (((p.run M c).out.val+1)*((p.run M c).out.val.size+1)) := by
  let k := (p.run M c).out.val
  let y (j : Fin k) : Run := ⟨.tape [.num j.val],3⟩
  constructor
  · change (scan (List.finRange k) y).out = _
    simp only [scan,y,List.flatMap_map,Cell.list_tape,flatMap_one,encode]
    rfl
  · have hh : (scan (List.finRange k) y).cost ≤ k*5 := by
      simpa only [List.length_finRange] using
        (scan_bound (v:=y) (List.finRange k) (n:=3) (b:=1)
          (fun _ _ => le_rfl) (fun _ _ => le_rfl))
    exact Nat.add_le_add_right (Nat.add_le_add_left hh _) _

theorem Lists.range (u : FastNat S n) : Lists S n (fun i => List.finRange (n i)) := by
  obtain ⟨a,ha,ta⟩ := u.quick
  obtain ⟨d,hf⟩ := tiny_iff.mp u.bits
  have hn (i : S) : (a.run (S.bank i) (S.input i)).out.val = n i := congrArg Cell.val (ha i)
  refine ⟨⟨indices a,fun i => ?_,?_⟩,by simp,d,fun i j _ => ?_⟩
  · exact (indices_run ..).1.trans (congrArg (fun m => encode (List.finRange m)) (hn i))
  · apply (((ta.scale n).add ((Budget.id S n).product (Tiny.const S 5))).add
      ((Budget.id S n).inc.product (Budget.inc u.bits))).le
    intro i
    apply (indices_run ..).2.trans
    rw [hn i]
    exact le_rfl
  · exact (Nat.size_le_size j.isLt.le).trans (hf i)

def Frame.atEntry (S : Frame) {A : S → Type} [∀ i, Key (A i)]
    (l : ∀ i, List (A i)) : Frame :=
  ⟨Σ i, {x : A i // x ∈ l i},fun i => S.p i.1,
    fun i => .pair (S.input i.1) (code i.2.val),fun i => S.bank i.1⟩

theorem Along.entry (l : ∀ i, List (A i)) :
    Along (S.atEntry l) S Sigma.fst :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,(Quick.input _).left⟩

theorem Lists.entry (a : Lists S g l) :
    Fast (S.atEntry l) (fun i => i.2.val) := by
  obtain ⟨d,h⟩ := a.fields
  exact ⟨(Quick.input _).right,tiny_iff.mpr ⟨d,fun i => h i.1 _ i.2.property⟩⟩

end UnitaryQFT.Preprocessing.Wired.Printer
