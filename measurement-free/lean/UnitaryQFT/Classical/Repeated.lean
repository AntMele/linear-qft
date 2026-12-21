import UnitaryQFT.Classical.SendSchedule

/-! Classical cost of the sequence of calls in Section V, given the
short list and its interval schedule. The generation cost of these
inputs is kept separate from translating their addresses. -/
namespace UnitaryQFT.Preprocessing.Schedule
open LinearQFT LinearQFT.Blocks
variable {n b N w L k G : ℕ}

def factor (k G : ℕ) := 8*G*(64*(k+1)*(G+1))

theorem translate_bound (s : Layout b n L)
    {gs : List (Gate w)} {ss : List (Step w N)} {ps : List (Packet N)}
    (hN : 0 < N) (hw : N ≤ G*(n+b)) (hg : gs.length ≤ G*(2*b))
    (hl : localCount ss ≤ G*(n + calls L*(2*b))) (hc : callCount ss ≤ calls L)
    (h : List.Forall₂ (Describes k) ps ss) :
    (deliver gs ps).2 ≤ factor k G * ((n + calls L*(2*b)) * digits (n+b)) := by
  have hn := s.dimensions.2.1
  have hd := digits_scale (show 0 < n+b by omega) hw
  have hs : (compile gs ss).length ≤ 8*G*(n + calls L*(2*b)) := by
    refine (size gs ss).trans ((Nat.add_le_add hl (Nat.mul_le_mul hc
      (Nat.mul_le_mul_left 7 hg))).trans ?_)
    nlinarith [Nat.zero_le (G*n)]
  calc
    _ ≤ (compile gs ss).length * (64 * (k+1) * digits N) := (deliver_spec hN gs h).2
    _ ≤ 8*G*(n + calls L*(2*b)) * (64*(k+1)*((G+1)*digits (n+b))) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul_left _ hd)
    _ = _ := by unfold factor; ring

theorem repeated_calls (C d A k G : ℕ) (hC : 5 ≤ C) (hd : 1 ≤ d) :
    ∃ T : ℕ, ∀ {n m L N w : ℕ}, 0 < m →
      let b := blockSize C n m
      ∀ _s : Layout b n L, ∀ (gs : List (Gate w)) (ss : List (Step w N))
        (ps : List (Packet N)) (generate : ℕ),
      0 < N → N ≤ G*(n+b) → gs.length ≤ G*(2*b) →
      localCount ss ≤ G*(n+calls L*(2*b)) → callCount ss ≤ calls L →
      List.Forall₂ (Describes k) ps ss → generate ≤ A * quasi d (2*b) →
      generate + (deliver gs ps).2 ≤ T * (n*digits n + m*digits m^d) := by
  obtain ⟨T,hT⟩ := listing_cost C d A (factor k G) hC hd
  refine ⟨T,?_⟩
  intro n m L N w hm b s gs ss ps gen hN hw hg hl hc h hgen
  exact hT n m L hm s gen _ hgen (translate_bound s hN hw hg hl hc h)

end UnitaryQFT.Preprocessing.Schedule
