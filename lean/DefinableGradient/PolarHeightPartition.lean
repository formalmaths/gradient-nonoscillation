module

public import DefinableGradient.PolarHeightSigns

/-! # Refining a finite state partition by the derivative signs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

/-- Theorem 4.8 (nri:polar), following eq:polar-sign. The nonempty
intersections with the sign fibers form exactly the refinement 𝔠. -/
def refinement (𝓐 : Set (Set (Point (dim C.m C.k)))) (f : Point (dim C.m C.k) → Point p) :=
  {D | ∃ A ∈ 𝓐, ∃ B ∈ Cost.cells (d := dim C.m C.k) (p := p) f,
    D = A ∩ B ∧ D.Nonempty}

/-- Theorem 4.8 (nri:polar). The refined partition is finite and
definable. Each member lies in a single original cell and a single sign fiber. -/
theorem partition (ha : 𝓐 ∈ Blocks.Part univ) (hfin : 𝓐.Finite) (hd : ∀ A ∈ 𝓐, C.S.DefSet A)
    (hf : C.S.DefMap univ f) :
    refinement C 𝓐 f ∈ Blocks.Part univ ∧ (refinement C 𝓐 f).Finite ∧
    (∀ D ∈ refinement C 𝓐 f, C.S.DefSet D) ∧
    (∀ D ∈ refinement C 𝓐 f, ∃ A ∈ 𝓐, D ⊆ A) ∧
    ∀ D ∈ refinement C 𝓐 f, ∃ B ∈ Cost.cells f, D ⊆ B := by
  obtain ⟨hb,hbfin,hbd⟩ := Cost.partition (d := dim C.m C.k) (p := p) hf
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rintro D ⟨_,_,_,_,_,hne⟩
    exact ⟨subset_univ _,hne⟩
  · intro x hx
    obtain ⟨A,⟨hA,hxA⟩,ua⟩ := ha.2 x hx
    obtain ⟨B,⟨hB,hxB⟩,ub⟩ := hb.2 x hx
    refine ⟨A ∩ B,⟨⟨A,hA,B,hB,rfl,x,hxA,hxB⟩,hxA,hxB⟩,?_⟩
    rintro _ ⟨⟨a,ha',b,hb',rfl,_⟩,hx'⟩
    rw [ua a ⟨ha',hx'.1⟩,ub b ⟨hb',hx'.2⟩]
  · apply ((hfin.prod hbfin).image (fun z ↦ z.1 ∩ z.2)).subset
    rintro _ ⟨a,h,b,h',rfl,_⟩
    exact ⟨(a,b),⟨h,h'⟩,rfl⟩
  · rintro _ ⟨a,h,b,h',rfl,_⟩
    exact (show Test C.S (fun x ↦ x ∈ a) from hd a h).conj
      (show Test C.S (fun x ↦ x ∈ b) from hbd b h')
  · rintro _ ⟨a,h,_,_,rfl,_⟩
    exact ⟨a,h,inter_subset_left⟩
  rintro _ ⟨_,_,b,h,rfl,_⟩
  exact ⟨b,h,inter_subset_right⟩

#print axioms refinement
#print axioms partition

end DefinableGradient.Polar.Height
