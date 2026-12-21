import UnitaryQFT.Decoder.GridRestore

/-! Move an assigned record down one scale. A child only sees the
parent record if its high bits agree with the child's fixed prefix.
The low bits are the child address. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff
variable {u t k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

def trim (x : Full (u+1)) : Full u := fun j => x ⟨j.val, by omega⟩
def prefixBits (x : Full (u+1)) (a : Full u) : Full (u+1) :=
  fun l => if h : l.val < 8*u then a ⟨l.val,h⟩ else x l

def Prefix (P : Partitions I) :=
  ∀ u c i j, j ∈ P.bucket u c i →
    trim (u:=u) (packed (P.addr (u+1) c j)) = packed (P.addr u c j) ∧
    prefixBits (packed (P.addr (u+1) c i)) (packed (P.addr u c j)) =
      packed (P.addr (u+1) c j)

omit [Fintype I] in
theorem orbit_prefix {a : Color → I → AddressBits t → I} {p : Color → I → AddressBits t}
    (h : Orbit.Free a) (hp : ∀ c i x, p c (a c i x) = p c i + x) :
    Prefix (Orbit.partition h hp) := by
  intro u c i j hj
  obtain ⟨x,rfl⟩ := Orbit.mem_fiber.mp hj
  change trim (packed (Orbit.low t (u+1) (p c (a c i (Orbit.low u t x))))) =
      packed (Orbit.low t u (p c (a c i (Orbit.low u t x)))) ∧
    prefixBits (packed (Orbit.low t (u+1) (p c i)))
      (packed (Orbit.low t u (p c (a c i (Orbit.low u t x))))) =
      packed (Orbit.low t (u+1) (p c (a c i (Orbit.low u t x))))
  rw [hp]
  constructor
  · funext l; rfl
  · funext l
    by_cases h₁ : l.val < 8*u
    · simp [prefixBits,packed,Orbit.low_bit,h₁]
    · simp [prefixBits,packed,Orbit.low_bit,h₁]

theorem trim_proj : Projection (trim (u:=u)) :=
  fun j => .inr ⟨(⟨j.1.val,by omega⟩,j.2),fun _ => rfl⟩

theorem prefix_proj (x : Full (u+1)) : Projection (prefixBits (u:=u) x) := by
  rintro ⟨l,j⟩
  by_cases h : l.val < 8*u
  · exact .inr ⟨(⟨l.val,h⟩,j),fun z => by simp [prefixBits,h]⟩
  · exact .inl ⟨x l,fun z => by simp [prefixBits,h]⟩

def narrow (a : Full (u+1)) (r : Rec (u+1)) : Rec u :=
  if r.1 && decide (prefixBits a (trim (u:=u) r.2) = r.2)
    then (true,trim r.2) else zeros _

theorem narrow_cost (a : Full (u+1)) :
    Computes (narrow (u:=u) a) (800*(1+8*u)) := by
  have hp : Projection (fun z : Rec (u+1) => trim (u:=u) z.2) :=
    trim_proj.comp Projection.snd
  have hn := (Computes.proj (Projection.fst (A:=Bool) (B:=Full (u+1)))).conjunction
    (compare_cost.pre (projPair ((prefix_proj a).comp hp) Projection.snd))
  have hs : Computes (fun z : Bool × Full u => if z.1 then (true,z.2) else zeros (Rec u))
      (width (Rec u)*180) :=
    Sort.choose_cost Projection.fst (projPair (Projection.const true) Projection.snd) (Projection.const _)
  apply ((hn.pair (.proj hp)).seq hs).mono
  simp only [Rec,Full,Bits,width_prod,width_array,width_bool,Fintype.card_fin]
  omega

def upper (P : Partitions I) (u : ℕ) (j : Place P u) :=
  home P (u+1) j.1 (center P u j)

def descend (P : Partitions I) (u : ℕ) (z : Banks P (u+1)) (j : Place P u) : Rec u :=
  narrow (packed (P.addr (u+1) j.1 (center P u j))) (z (upper P u j))

theorem descend_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (descend P u) (7200 * price I u) := by
  have hh (j : Place P u) : Computes (fun z => descend P u z j) (800*(1+8*u)) :=
    (narrow_cost _).pre (Sort.get_proj _)
  apply (Computes.assemble (f:=descend P u) hh).mono
  have h := Nat.mul_le_mul (place_count hs) (Nat.mul_le_mul_left 800
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)))
  exact h.trans_eq (by unfold price; ring)

theorem blank_descend (z : Banks P (u+1)) : Blank (descend P u z) := by
  intro j
  unfold descend narrow
  split <;> simp

theorem descend_names (D : P.Refinement) (hp : Prefix P) (hu : 1 ≤ u)
    (z : Banks P (u+1)) (c : Color) (i : I) :
    names (descend P u z) c i ↔ names z c i := by
  let j := home P u c i
  let b := center P u j
  have hb : i ∈ P.bucket u c b := by
    change i ∈ P.bucket u j.1 (center P u j)
    rw [center_eq]
    exact P.mem _ _ _
  have hx : upper P u j = home P (u+1) c i := by
    have hm := P.nested D hu (Nat.le_succ _) c b hb
    exact congrArg (Sigma.mk c) (Subtype.ext (P.same _ _ _ _ hm).symm)
  obtain ⟨hl,hh⟩ := hp _ _ _ _ hb
  change accepts (narrow (packed (P.addr (u+1) c b)) (z (upper P u j))) _ ↔ _
  rw [hx]
  constructor
  · intro hn
    unfold narrow at hn
    split at hn
    next ht =>
      have he : trim (u:=u) (z (home P (u+1) c i)).2 = packed (P.addr u c i) := hn.2
      obtain ⟨hv,he'⟩ := Bool.and_eq_true _ _ |>.mp ht
      exact ⟨hv,(of_decide_eq_true he').symm.trans (by rw [he,hh])⟩
    next => simp [accepts,Rec] at hn
  · intro hi
    simp [narrow,hi.1,hi.2,hl,hh,accepts]

theorem descend_store (D : P.Refinement) (hp : Prefix P) (hu : 1 ≤ u)
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {E : Finset I} {a : I → Color} (fit : P.Fits (u+1) E a) :
    descend P u (record P (u+1) (P.store (u+1) E a)) = record P u (P.store u E a) := by
  have h : P.Fits u E a := fun i hi j hj he hb =>
    fit i hi j hj he (P.nested D hu (Nat.le_succ _) _ _ hb)
  apply banks_ext hs (blank_descend _) (blank_record _)
  intro c i
  rw [descend_names D hp hu,names_store h,names_store fit]

def joinRecords (x : Banks P u × Banks P u) (j : Place P u) :=
  if (x.1 j).1 then x.1 j else x.2 j

theorem join_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (joinRecords (P:=P) (u:=u)) (1620*price I u) := by
  have hl (j : Place P u) : Projection (fun z : Banks P u × Banks P u => z.1 j) :=
    (Sort.get_proj j).comp Projection.fst
  have hh (j : Place P u) : Computes (fun z => joinRecords z j) (width (Rec u)*180) :=
    Sort.choose_cost (Projection.fst.comp (hl j)) (hl j) ((Sort.get_proj j).comp Projection.snd)
  apply (Computes.assemble (f:=joinRecords) hh).mono
  simp only [Rec,Full,Bits,width_prod,width_array,width_bool,Fintype.card_fin,mul_one]
  exact (Nat.mul_le_mul (place_count hs) (Nat.mul_le_mul_right 180
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)))).trans_eq (by unfold price; ring)

end UnitaryQFT.Voting.Grid
