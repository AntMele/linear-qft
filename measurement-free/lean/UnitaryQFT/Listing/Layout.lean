import UnitaryQFT.Listing.Pair

/-! A recursive specification of the overlapping gate list.
The recursion ends with the sole remaining block or pair. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n b w r L : ℕ} {d : ℝ} {gs : List (Gate (2*b+w))}

def layout (gs : List (Gate (2*b+w))) :
    {n L : ℕ} → Layout b n L → List (Gate (n+(2*b+w)))
  | n,_,.last _ _ => leaf n (by omega : n ≤ 2*b) gs
  | _,_,.more (q:=q) _ (.last _ _) => leaf (b+q) (by omega : b+q ≤ 2*b) gs
  | _,_,.more _ (.more (q:=r) h t) =>
    beginStep b r gs ++ (layout gs (.more h t)).map (Gate.relocate (low b (b+r) (2*b+w)))

theorem single (gs : List (Gate (2*b+w))) (hn : 0 < n) (hs : n ≤ b) :
    layout gs (.last hn hs) = leaf n (by omega : n ≤ 2*b) gs := rfl

theorem double (gs : List (Gate (2*b+w))) (hb : 0 < b) (hn : 0 < n) (hs : n ≤ b) :
    layout gs (.more hb (.last hn hs)) = leaf (b+n) (by omega : b+n ≤ 2*b) gs := rfl

theorem many (gs : List (Gate (2*b+w))) (hb : 0 < b) (u : Layout b r L) :
    layout gs (.more hb (.more hb u)) = beginStep b r gs ++
      (layout gs (.more hb u)).map (Gate.relocate (low b (b+r) (2*b+w))) := by
  cases u <;> rfl

theorem lead_iso (b r : ℕ) : IsIso (lead b r) := by
  rw [lead,← first_pair]
  exact ((((adj_iso (qft_iso b)).onRight (Word b)).mul (pair_iso b)).onLeft _).coords _ _

theorem join_symm (b q : ℕ) :
    (fun z : Word b × Word q => joinWord z.1 z.2) ∘ (joinEquiv b q).symm = id :=
  funext (joinEquiv b q).apply_symm_apply

theorem pack_symm (b q : ℕ) :
    (fun z : Word b × Word q => joinWord (reflected z.1) (reflected z.2)) ∘
      (packOut b q).symm = reflected := by
  funext x
  obtain ⟨⟨a,y⟩,rfl⟩ := (packOut b q).surjective x
  rw [Function.comp_apply, Equiv.symm_apply_apply, reflected_out]

set_option maxHeartbeats 550000 in
theorem layout_correct (h : Acts gs (line w) (line w) (qft (2*b)) d)
    (hd : 0 ≤ d) (s : Layout b n L) :
    Acts (layout gs s) (line (2*b+w)) (line (2*b+w) ∘ reflected) s.approx (calls L*d) := by
  induction s with
  | last _ ha =>
    rw [single, Layout.approx,show calls 1 = 1 from rfl,Nat.cast_one,one_mul]
    exact leaf_correct _ _ h
  | @more q l hb t ih =>
    cases t with
    | last _ hq =>
      have he : (@retained b q b) = full := funext fun _ => funext (retained_short hq _)
      rw [double,Layout.approx,Layout.approx,he,←exact_step,show calls 2 = 1 from rfl,
        Nat.cast_one, one_mul]
      exact leaf_correct _ _ h
    | @more r k hq u =>
      have hi := Acts.low (x:=id) (y:=reflected) b ih (by positivity) reflected
        (Function.Involutive.injective reflect_twice)
      have hh := ((begin_correct h hd r).thenDo hi (lead_iso _ _)).reindex
        (packOut b (b+r)).symm (joinEquiv b (b+r)).symm
      have hk := u.dimensions.1
      have hc : calls (k+1+1) = 1+1+calls (k+1) := by unfold calls;omega
      rw [many,Layout.approx,hc,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul]
      convert hh using 1
      · exact congrArg (fun f => line (2*b+w) ∘ f) (join_symm b (b+r)).symm
      · exact congrArg (fun f => line (2*b+w) ∘ f) (pack_symm b (b+r)).symm

theorem layout_size (s : Layout b n L) (gs : List (Gate (2*b+w))) :
    (layout gs s).length ≤ calls L * (8*(gs.length+9*(2*b))) := by
  induction s with
  | @last a _ ha =>
    rw [single,show calls 1 = 1 from rfl,one_mul]
    exact (leaf_size a (by omega : a ≤ 2*b) gs).trans (by omega)
  | @more q l hb t ih =>
    cases t with
    | last =>
      rw [double,show calls 2 = 1 from rfl,one_mul]
      exact (leaf_size (b+q) (by omega : b+q ≤ 2*b) gs).trans (by omega)
    | @more r k _ u =>
      have hk := u.dimensions.1
      have hc : calls (k+1+1) = 1+1+calls (k+1) := by unfold calls;omega
      rw [many,List.length_append,beginStep,List.length_map,List.length_map,hc,add_mul]
      exact Nat.add_le_add ((pair_size b gs).trans (by omega)) ih

end UnitaryQFT.Preprocessing.Listing
