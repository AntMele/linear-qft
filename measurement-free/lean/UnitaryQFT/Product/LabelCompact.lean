import UnitaryQFT.Product.LabelShrink

/-! Compact until the table has only a constant multiple of the
number of requests. The cost is geometric in the table size. No
request is lost, even when several ask for the same block. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort

variable {n a d c b C : ℕ}

abbrev Packets (n a d : ℕ) :=
  Query (Fin n) (Word (2^d)) a × (Fin n → Word d)

def result (x : Packets n a d) (i : Fin n) : Bool :=
  bit (x.1.2 (x.1.1 i)) (x.2 i).val

def Compact (C n a c d : ℕ) : Prop :=
  ∃ F : Packets n a d → Packets n c d,
    Computes F (2*C*2^a*((a+1)^3+2^d)) ∧ ∀ x, result (F x) = result x

theorem compactors :
    ∃ C : ℕ, ∀ {n a c d : ℕ}, 25 ≤ c → 32768*n ≤ 2^c → c ≤ a → Compact C n a c d := by
  obtain ⟨C,hC⟩ := half_compactor
  refine ⟨C,?_⟩
  intro n a c d hc hn ha
  induction a,ha using Nat.le_induction with
  | base =>
    exact ⟨_,(Computes.proj (Projection.self _)).mono (Nat.zero_le _),fun _ => rfl⟩
  | succ a h ih =>
    obtain ⟨f,hf,he⟩ := hC (a:=a) (n:=n) (Word (2^d)) (by omega)
      (hn.trans (Nat.pow_le_pow_right (by decide) h))
    obtain ⟨g,hg,hge⟩ := ih
    rw [width_word] at hf
    have hu := ((hf.pre Projection.fst).pair (Computes.proj
      (show Projection (fun z : Packets n (a+1) d => z.2) from Projection.snd))).seq hg
    refine ⟨_,hu.mono ?_,fun x => ?_⟩
    · rw [add_zero,pow_succ]
      calc
        _ ≤ C*(2^a*2)*((a+2)^3+2^d) + 2*C*2^a*((a+1+1)^3+2^d) := by gcongr;omega
        _ = _ := by ring
    · rw [hge]
      funext i
      exact congrArg (fun w : Word (2^d) => bit w (x.2 i).val) (congrFun (he x.1) i)

def atLow (d : ℕ) {s : ℕ} (x : Word s) : Word d := ↑x.val

def start (a d : ℕ) {s : ℕ} (x : Word s × (Fin n → Word (logSize s))) : Packets n a d :=
  ((fun i => Lookup.high a d (x.2 i),Lookup.block d x.1),fun i => atLow d (x.2 i))

theorem start_proj (s n a d : ℕ) : Projection (start (s:=s) (n:=n) a d) := by
  have ha : Projection (fun x : Fin n → Word (logSize s) =>
      fun i => Lookup.high a d (x i)) :=
    fun z => ((Lookup.high_proj _ _ _).comp (get_proj z.1)) z.2
  have hb : Projection (fun x : Fin n → Word (logSize s) =>
      fun i => atLow d (x i)) :=
    fun z => ((Projection.widen _ _).comp (get_proj z.1)) z.2
  exact projPair (projPair (ha.comp Projection.snd)
    ((Lookup.block_proj _ _ _).comp Projection.fst)) (hb.comp Projection.snd)

theorem split_bit {s l : ℕ} (h : l = a+d) (x : Word s) (i : Word l) :
    bit (Lookup.block d x (Lookup.high a d i)) (atLow d i).val = bit x i.val := by
  have hi : i.val / 2^d < 2^a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← h]
    exact ZMod.val_lt i
  have hj : i.val % 2^d < 2^d := Nat.mod_lt _ (by positivity)
  rw [atLow,ZMod.val_natCast,Lookup.block,Lookup.high,Lookup.high,ZMod.val_natCast,
    Nat.mod_eq_of_lt hi,bit_cast _ hj,Nat.testBit_div_two_pow,Nat.mod_add_div]
  rfl

theorem start_result {s q : ℕ} (h : logSize s = a+d)
    (x : Word s × Addresses s q) : result (start a d x) = readAt x :=
  funext fun _ => split_bit h _ _

def refineKeys (b d : ℕ) {l : ℕ} (x : Packets n c l) : Packets n (c+b) d :=
  ((fun i => joinEquiv c b (x.1.1 i,Lookup.high b d (x.2 i)),
    fun k => Lookup.block d (x.1.2 ((joinEquiv c b).symm k).1) ((joinEquiv c b).symm k).2),
    fun i => atLow d (x.2 i))

theorem refineKeys_proj (b d n c l : ℕ) : Projection (refineKeys (n:=n) (c:=c) (l:=l) b d) := by
  have hh : Projection (joinEquiv c b) := fun j => .inr (Wiring.join c b j)
  apply projPair
  · apply projPair
    · rintro ⟨i,j⟩
      exact (hh.comp (projPair ((get_proj i).comp (Projection.fst.comp Projection.fst))
        ((Lookup.high_proj _ _ _).comp ((get_proj i).comp Projection.snd)))) j
    · rintro ⟨k,j⟩
      exact ((Lookup.high_proj _ _ (2^d*((joinEquiv c b).symm k).2.val)).comp
        ((get_proj ((joinEquiv c b).symm k).1).comp (Projection.snd.comp Projection.fst))) j
  · rintro ⟨i,j⟩
    exact ((Projection.widen _ _).comp ((get_proj i).comp Projection.snd)) j

theorem refine_result {l : ℕ} (h : l = b+d) (x : Packets n c l) :
    result (refineKeys b d x) = result x := by
  funext i
  simp only [result,refineKeys,Equiv.symm_apply_apply]
  exact split_bit h _ _

theorem finish_reads (d : ℕ) (hn : n ≤ 2^a) :
    Computes (result (n:=n) (a:=a) (d:=d))
      (10000*2^a*(a+1)^2*(a+1+2^d) + n*(616*2^d)) := by
  let Z := (Fin n → Word (2^d)) × (Fin n → Word d)
  let f (z : Z) (i : Fin n) := addressBit (z.1 i,↑(z.2 i).val)
  have hc (i : Fin n) : Computes (fun z => f z i) (616*2^d) :=
    (addressBit_cost (s:=2^d) (show 0 < 2^d by positivity)).pre
      (projPair ((get_proj i).comp Projection.fst)
        ((Projection.widen _ _).comp ((get_proj i).comp Projection.snd)))
  have ht := (((Lookup.lookup (Word (2^d)) hn).pre Projection.fst).pair (Computes.proj
    (show Projection (fun x : Packets n a d => x.2) from Projection.snd))).seq
    (Computes.assemble (f:=f) hc)
  rw [width_word,add_zero,Fintype.card_fin] at ht
  convert ht using 1
  funext x i
  have he : 2*2^d ≤ 2^logSize (2^d) := Nat.le_pow_clog (by decide : 1 < 2) _
  have hh := ZMod.val_lt (x.2 i)
  simp only [result,f,addressBit,Function.comp_apply,ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : (x.2 i).val < 2^logSize (2^d))]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
