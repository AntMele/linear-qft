import UnitaryQFT.Listing.Meter

/-! Classical generation time outside the short circuit. Both
gate lists are produced from the same short list. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n b w m L G K u v d : ℕ}

theorem address_bound (s : Layout b n L) (hw : w ≤ G*(2*b)) :
    addressBits n (2*b) w ≤ (G+4)*volume n b L ∧
    addressBits n (2*b) w ≤ (2*G+6)*digits (n+b) := by
  have hn := s.dimensions.2.1
  have hb : 2*b ≤ calls L * (2*b) :=
    Nat.le_mul_of_pos_left _ (by unfold calls;omega)
  have h₁ : n + (2*b+w)+2 ≤ (G+4)*volume n b L := by
    have := hw.trans (Nat.mul_le_mul_left G hb)
    unfold volume
    nlinarith
  have h₂ : n + (2*b+w)+2 ≤ (2*G+5)*(n+b) := by nlinarith
  exact ⟨(digits_le _).trans h₁,digits_scale (by omega) h₂⟩

def tariff (G : ℕ) := (2000000*G+8000000)*(2*G+6)

theorem work_bound (gs : List (Gate (2*b+w))) (s : Layout b n L)
    (hw : w ≤ G*(2*b)) (hg : gs.length ≤ G*(2*b)) :
    work gs s ≤ tariff G * (volume n b L * digits (n+b)) := by
  let D := addressBits n (2*b) w
  let V := volume n b L
  let l := emit gs s
  let c := Control.withControl l
  obtain ⟨hd,hD⟩ := address_bound s hw
  have h₀ : 1 ≤ D := digits_pos (by omega)
  have hp := serialize_bound l (D:=D) (Nat.clog_mono_right 2 (by omega)) h₀
  have hc := serialize_bound c (D:=D) (Nat.clog_mono_right 2 (by omega)) h₀
  have hn : n ≤ V := Nat.le_add_right _ _
  have hv : 1 ≤ V := s.dimensions.2.1.trans_le hn
  have hl : L ≤ V := s.count_le.trans hn
  have ht := visit_bound (L:=L) (n:=n) s.dimensions.2.2.1 G hg
  have hp' : l.length ≤ (8*(G+9)+2)*V := emit_bound s gs hg
  have hc' : c.length ≤ 75*l.length := Control.withControl_size l
  let f := D + L + 1 + (visits (2*b) gs.length L + 4*n + l.length) +
    (1+l.length+c.length)
  have hu : f*1024 + (1+4*l.length) + (1+4*c.length) ≤ (2000000*G+8000000)*V := by
    unfold f
    change visits _ _ _ ≤ _ * V at ht
    change D ≤ _ * V at hd
    nlinarith only [hn,hv,hl,ht,hp',hc',hd, Nat.zero_le (G*V)]
  calc
    _ = f*(1024*D) + serialize l + serialize c := rfl
    _ ≤ f*(1024*D) + (1+4*l.length)*D + (1+4*c.length)*D := by gcongr
    _ = (f*1024+(1+4*l.length)+(1+4*c.length))*D := by ring
    _ ≤ (2000000*G+8000000)*V * ((2*G+6)*digits (n+b)) := Nat.mul_le_mul hu hD
    _ = _ := by unfold tariff V; ring

/-- Only the cost of the short generator is supplied. The translation,
padding, control and output costs are those of the lists in emit_correct. -/
theorem time (K G A d : ℕ) (hk : 0 < K) (hd : 1 ≤ d) :
    ∃ T : ℕ, ∀ {n m w L : ℕ}, 0 < m →
      let b := blockSize (5*K) n m
      ∀ (s : Layout b n L) (gs : List (Gate (2*b+w))) (gen : ℕ),
      w ≤ G*(2*b) → gs.length ≤ G*(2*b) → gen ≤ A * quasi d (2*b) →
      gen + work gs s ≤ T*(n*digits n+m*digits m^d) := by
  obtain ⟨T,ht⟩ := listing_cost (5*K) d A (tariff G) (by omega) hd
  refine ⟨T,?_⟩
  intro n m w L hm b s gs gen hw hg h
  exact ht n m L hm s gen _ h (work_bound gs s hw hg)

end UnitaryQFT.Preprocessing.Listing
