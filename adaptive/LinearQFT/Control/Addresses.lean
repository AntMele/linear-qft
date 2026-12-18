import LinearQFT.Control.Scalars

/-! Word lengths during gate generation and the addresses of scans. -/

namespace LinearQFT.Control

def Locator.peak (s : State) (x : Locator) :=
  max (x.tag.peak s) (max (x.index.peak s) (x.pos.peak s))

theorem Locator.short (x : Locator) : Short (fun s => x.peak s) :=
  x.tag.short.max (x.index.short.max x.pos.short)

def Locations.peak (s : State) (x : Locations) := max (x.left.peak s) (x.right.peak s)

theorem Locations.short (x : Locations) : Short (fun s => x.peak s) :=
  x.left.short.max x.right.short

def Locations.rangePeak (s : State) (m : Term) (x : Locations) :=
  Finset.univ.sup (fun i : Fin (m.eval s) => x.peak (s.bind i.val))

theorem Locations.shortRange (x : Locations) (m : Term) :
    Short (fun s => x.rangePeak s m) := x.short.each m

def Query.peak (s : State) : Query → ℕ
  | .toss p m => max (p.peak s) (m.peak s)
  | .check x p m | .discard x p m => max (max (p.peak s) (m.peak s)) (x.rangePeak s m)
  | .release x y p m =>
    max (max (p.peak s) (m.peak s)) (max (x.rangePeak s m) (y.rangePeak s m))
  | .meter x p => max (x.peak s) (p.peak s)
  | .pair x p => max (x.peak s) (p.peak s)

theorem Query.short (q : Query) : Short (fun s => q.peak s) := by
  cases q with
  | toss p m => exact p.short.max m.short
  | check x p m | discard x p m => exact (p.short.max m.short).max (x.shortRange m)
  | release x y p m =>
    exact (p.short.max m.short).max ((x.shortRange m).max (y.shortRange m))
  | meter x p | pair x p => exact x.short.max p.short

def OpCode.peak (s : State) : OpCode → ℕ
  | .had x | .flip x | .reset x => x.peak s
  | .phase i p z => max (i.peak s) (max (p.peak s) (z.peak s))
  | .cnot x y => max (x.peak s) (y.peak s)
  | .inverse op => max (s.width+1) (op.peak s)

theorem OpCode.short (op : OpCode) : Short (fun s => op.peak s) := by
  induction op with
  | had x | flip x | reset x => exact x.short
  | phase i p z => exact i.short.max (p.short.max z.short)
  | cnot x y => exact x.short.max y.short
  | inverse op ih => exact Short.width.max ih

def Kernel.peak (s : State) : Kernel → ℕ
  | .skip => 1
  | .emit op => op.peak s
  | .seq a b => max (a.peak s) (b.peak s)
  | .test v a b => max (v.peak s) (max (a.peak s) (b.peak s))
  | .forEach n _ b =>
    max (n.peak s) (Finset.univ.sup (fun j : Fin (n.eval s) => b.peak (s.bind j.val)))

theorem Kernel.short (k : Kernel) : Short (fun s => k.peak s) := by
  induction k with
  | skip => exact Short.const 1
  | emit op => exact op.short
  | seq a b ha hb => exact ha.max hb
  | test v a b ha hb => exact v.short.max (ha.max hb)
  | forEach n _ b ih => exact n.short.max (ih.each n)

end LinearQFT.Control
