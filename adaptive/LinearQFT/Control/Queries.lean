import LinearQFT.Control.Sensor

/-! Building fixed read instructions from address and size formulas. -/

namespace LinearQFT.Control
open Assembly

variable {X : Type} {s : Scope X} {v : X → Span} {x y : X → Row} {c : X → Cell}
  {p m : X → ℕ}

theorem Located.build (hv : Located s v) : ∃ a : Locator, ∀ i, a.span (s i) = v i := by
  obtain ⟨a,ha⟩ := Named.build hv
  exact ⟨a,fun i => by rw [Locator.span,ha]; rfl⟩

theorem CellArgs.build (hc : CellArgs s c) : ∃ a : Locations, ∀ i, a.cell (s i) = c i := by
  obtain ⟨l,hl⟩ := hc.left.build
  obtain ⟨r,hr⟩ := hc.right.build
  exact ⟨⟨l,r⟩,fun i => by simp [Locations.cell,hl,hr]⟩

theorem RowArgs.build (hx : RowArgs s x) : ∃ a : Locations, ∀ i, a.row (s i) = x i := by
  let t (j : X × ℕ) := (s j.1).bind j.2
  have he : ScopeExt s t Prod.fst := fun hv => (Known.pull hv Prod.fst).bind Prod.snd
  have hj : Known t Prod.snd := ⟨.load 0 (.lit 0),fun _ => rfl⟩
  obtain ⟨a,ha⟩ := (hx.resolve he hj).build
  exact ⟨a,fun i => funext (fun j => ha (i,j))⟩

def Queries (s : Scope X) (r : X → Sensor) := ∃ q : Query, ∀ i, q.eval (s i) = r i

namespace Queries

theorem toss (hp : Known s p) (hm : Known s m) (hw : ∀ i, p i ≤ (s i).width) (hs : ∀ i, m i ≤ (s i).width) :
    Queries s (fun i => .toss (p i) (m i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  exact ⟨.toss a b,fun i => by simp [Query.eval,ha,hb,min_eq_left (hw i),min_eq_left (hs i)]⟩

theorem check (hx : RowArgs s x) (hp : Known s p) (hm : Known s m)
    (hw : ∀ i, p i ≤ (s i).width) (hs : ∀ i, m i ≤ (s i).width) :
    Queries s (fun i => .check (x i) (p i) (m i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,hc⟩ := hx.build
  exact ⟨.check c a b,fun i => by simp [Query.eval,ha,hb,hc,min_eq_left (hw i),min_eq_left (hs i)]⟩

theorem pair (hc : CellArgs s c) (hp : Known s p) (hw : ∀ i, p i ≤ (s i).width) :
    Queries s (fun i => .pair (c i) (p i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hc.build
  exact ⟨.pair b a,fun i => by simp [Query.eval,ha,hb,min_eq_left (hw i)]⟩

theorem meter (hv : Located s v) (hp : Known s p) (hw : ∀ i, p i ≤ (s i).width) :
    Queries s (fun i => .meter (v i) (p i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hv.build
  exact ⟨.meter b a,fun i => by simp [Query.eval,ha,hb,min_eq_left (hw i)]⟩

theorem discard (hx : RowArgs s x) (hp : Known s p) (hm : Known s m)
    (hw : ∀ i, p i ≤ (s i).width) (hs : ∀ i, m i ≤ (s i).width) :
    Queries s (fun i => .discard (x i) (p i) (m i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,hc⟩ := hx.build
  exact ⟨.discard c a b,fun i => by simp [Query.eval,ha,hb,hc,min_eq_left (hw i),min_eq_left (hs i)]⟩

theorem release (hx : RowArgs s x) (hy : RowArgs s y) (hp : Known s p) (hm : Known s m)
    (hw : ∀ i, p i ≤ (s i).width) (hs : ∀ i, m i ≤ (s i).width) :
    Queries s (fun i => .release (x i) (y i) (p i) (m i)) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,hc⟩ := hx.build
  obtain ⟨d,hd⟩ := hy.build
  exact ⟨.release c d a b,fun i => by simp [Query.eval,ha,hb,hc,hd,min_eq_left (hw i),min_eq_left (hs i)]⟩

end Queries
end LinearQFT.Control
