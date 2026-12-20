module

public import DefinableGradient.ReturnHeightRetain
public import DefinableGradient.ReturnHeightAreaFixed
public import DefinableGradient.ReturnHeightGraph

/-! # One height for all comparison rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Height

/-- Lemma 6.6 (nri:height). One height for all comparison rows. -/
theorem height_original : HeightStatement := by
  intro C q n b τ l ρ H hb hτ hl hρ hH D W hw _hop hg O hO ho _hdO y hy dual T
    φ hφ hd F hcount reg bad
  obtain ⟨U,hU,hopen,hus,hfail⟩ :=
    common_open (φ := φ) hb hτ hl hρ hH hg hO ho hy hφ q.pos hw hd
  refine ⟨U,hU,hopen,hus,?_⟩
  intro ξ hξ
  have h := fun i ↦ height_graphs C (b := b) (τ := τ) (l := l) (i := i) q.pos hw ho hy hφ hd
  have hb' := bad_radii C (fun i ↦ (h i).1) (fun i ↦ (h i).2.2.1) (hus hξ) b
  exact fixed_bound (C := C) (q := q.val) (n := n) (φ := φ) hb hτ hl hρ hO ho hy hφ
    hcount (hus hξ) (hfail ξ hξ) hb'.2
    (fun i ↦ (area_domains C (h i).1 (h i).2.1 (hus hξ)).2.1)

#print HeightStatement
#check @height_original
#print axioms height_original

end DefinableGradient.Return
