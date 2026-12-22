import UnitaryQFT.Printer.Range

/-! Each input record drives one invocation of the body. Counting the scans of the resulting fragments makes their concatenation linear in their combined length. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {f v w : S → Cell} {r : T → S}
variable {A B D I J : S → Type} [∀ i, Key (A i)] [∀ i, Key (B i)] [∀ i, Key (D i)]
  {u : ∀ i, A i} {v₁ : ∀ i, B i}
variable {l : ∀ i, List (A i)}
variable {F : ∀ i, A i → List (B i)}

theorem encode_list {α : Type} [Key α] (l : List α) : (encode l).list = l.map code :=
  Cell.list_tape _

theorem scan_out {α β : Type} [Key α] [Key β] (l : List α) (v : Cell → Run) (f : α → List β)
    (h : ∀ x ∈ l, (v (code x)).out = encode (f x)) :
    (scan (l.map code) v).out = encode (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    simp only [scan,encode,Cell.tape.injEq] at hh
    simp only [scan,List.map_cons,List.flatMap_cons,h _ (List.mem_cons_self ..),hh,
      encode,List.map_append,Cell.list_tape]

theorem scan_cost {α β : Type} [Key α] [Key β] {q d : ℕ} (l : List α)
    (v : Cell → Run) (f : α → List β)
    (h : ∀ x ∈ l, (v (code x)).out = encode (f x))
    (ht : ∀ x ∈ l, (v (code x)).cost ≤ q)
    (hb : ∀ x ∈ l, (f x).length ≤ d) :
    (scan (l.map code) v).cost ≤ l.length*(1+q+d) := by
  rw [←List.length_map (f:=code) (as:=l)]
  refine scan_bound _ ?_ ?_
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact ht x hx
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    rw [h _ hx,encode,Cell.list_tape,List.length_map]
    exact hb x hx

theorem times_bound {α β : Type} {v : α → List β} {l : List α} {b : ℕ}
    (h : ∀ i ∈ l, (v i).length ≤ b) : (l.flatMap v).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))) (h i (by simp))

theorem walk_cost {N k D m : ℕ} (h : N ≤ k) :
    N*(1+(m+1)*D+m) ≤ (k*(m+1)+1)*(D+1) := by
  calc
    _ = N*(m+1)*(D+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ h).trans (Nat.le_succ _))

theorem Lists.flatMapAt (a : Lists S g l)
    (u : Lists (S.atEntry l) (fun i => b i.1) (fun i => F i.1 i.2.val)) :
    Lists S (fun i => g i*(b i+1)) (fun i => (l i).flatMap (F i)) := by
  obtain ⟨c,hc,tc⟩ := a.program
  obtain ⟨d,hd,e,td⟩ := u.program
  obtain ⟨q,hq⟩ := u.fields
  let v (i : S) (x : Cell) := d.run (S.bank i) (.pair (S.input i) x)
  have he (i : S) (x) (hx : x ∈ l i) : (v i (code x)).out = encode (F i x) := hd ⟨i,x,hx⟩
  have hb (i : S) (x) (hx : x ∈ l i) : (F i x).length ≤ b i := u.bound ⟨i,x,hx⟩
  have hv : Budget S (fun i => g i*(b i+1))
      (fun i => (scan ((l i).map code) (v i)).cost) := by
    have hu : Tiny S (units S e) := tiny_iff.mpr ⟨e,fun _ => le_rfl⟩
    refine (Budget.id S _).inc.product hu.inc |>.le (fun i => ?_)
    exact (scan_cost _ (v i) (F i) (he i) (fun x hx => td ⟨i,x,hx⟩) (hb i)).trans
      (walk_cost (a.bound i))
  refine ⟨⟨.walk c d,fun i => ?_,?_⟩,fun i => ?_,q,?_⟩
  · change (scan (Out S c i).list (v i)).out = _
    rw [hc,encode_list]
    exact scan_out _ _ _ (he i)
  · apply ((tc.mono (h:=fun i => g i*(b i+1)) (fun i => Nat.le_mul_of_pos_right _ (by omega))).add hv).inc.le
    intro i
    change Time S c i + (scan (Out S c i).list (v i)).cost + 1 ≤ _
    rw [hc,encode_list]
  · exact (times_bound (hb i)).trans (Nat.mul_le_mul (a.bound i) (Nat.le_succ _))
  · intro i x hx
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    exact hq ⟨i,y,hy⟩ x hx

end UnitaryQFT.Preprocessing.Wired.Printer
