module

public import DefinableGradient.CapTraceOriginal
public import DefinableGradient.CapRangeOriginal
public import DefinableGradient.Return

/-! # The cap parameters and transformed cost for Proposition 6.8 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-cap-level). The complete
family of caps in Setting 5.1. Its parameters, energies, attained set,
and fixed-cap fibers are independent of the distinguished cap. -/
def model (C : Excursions.Data) (L : Field C) : CapData where
  C := C
  L := L
  center := EuclideanSpace.single ⟨0,C.k.pos⟩ 1
  radius := 1/8
  unit := by simp
  size := by constructor <;> norm_num

variable (D : CapData)

/-- Proposition 6.8 (prop:return, eq:return-cap-level). The cost of
a trial triple, using the inverse metric at the fixed polar point. -/
def cost (y : Point (D.C.m + 1)) (x : AtlasTriple D) : ℝ :=
  ⟪x.2.1, toEuclideanLin (D.L.gbar y)⁻¹ x.2.1⟫ + ‖x.2.2‖^2

/-- Proposition 6.8 (prop:return, eq:return-cap-level). Supply the
transforms of Lemma 5.4. The dual metric is positive by Lemma 4.7. -/
theorem transforms :
    ∃ d p, Transform D (cost D) d p := by
  let d := fun (y : Point (D.C.m + 1)) (x : AtlasTriple D) ↦
    concatenate (toEuclideanLin (D.L.gbar y)⁻¹ x.2.1) (D.L.a y • x.2.2)
  refine ⟨d,fun y x ↦ concatenate x.1 (compactify (d y x)),?_⟩
  intro y hy x
  refine ⟨add_nonneg ?_ (sq_nonneg _),rfl,rfl,rfl⟩
  have hg := ((Comparison.metric_bounds D.C D.L).1 y hy).2
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact hg.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- Proposition 6.8 (prop:return, eq:return-cap-minimum). The level
closure is nonempty because the energy is attained in the cap. Thus
the selected triple belongs to the level as well as minimizing cost
there, even away from the restricted base of the smooth bands. -/
theorem minimum_on_level {ν : Point D.C.k × ℝ} {y : Point (D.C.m + 1)} {E : ℝ}
    (he : E ∈ D.energies (D.capAt ν) y) {v : AtlasTriple D}
    (h : ∀ x ∈ D.level ν y E, v ∈ D.level ν y E ∧ cost D y v ≤ cost D y x) :
    v ∈ D.level ν y E ∧ ∀ x ∈ D.level ν y E, cost D y v ≤ cost D y x := by
  obtain ⟨z,hz,rfl⟩ := he
  exact ⟨(h _ (subset_closure (mem_image_of_mem _ (show
    z ∈ {u ∈ D.capAt ν ∩ D.dirs y | D.L.f (y,u) = D.L.f (y,z)} from ⟨hz,rfl⟩)))).1,
    fun x hx ↦ (h x hx).2⟩

/-- Proposition 6.8 (prop:return, eq:return-bands). The only energies
missing from the open band images are among the exceptional values
of Lemma 5.4, whose number is bounded by the same uniform integer. -/
theorem ranges {r l N : ℕ} {A : Set ℝ} {ρ : ℝ} {g : Fin l → ℝ} {α β : Fin r → ℝ}
    {e : Fin r → ℝ → ℝ} (hn : r + l ≤ N) (hp : Levels.Pieces A α β g)
    (he : ∀ i, BijOn (e i) (Ioo 0 ρ) (Ioo (α i) (β i))) :
    (⋃ i, e i '' Ioo 0 ρ) ⊆ A ∧ (A \ ⋃ i, e i '' Ioo 0 ρ).encard ≤ N := by
  have h : (⋃ i, e i '' Ioo 0 ρ) = ⋃ i, Ioo (α i) (β i) :=
    iUnion_congr fun i ↦ (he i).image_eq
  rw [hp.2.2.2.2,h]
  refine ⟨subset_union_left,?_⟩
  have hh : (range g).encard ≤ l := by
    rw [← image_univ]
    exact (encard_image_le _ _).trans_eq (by simp [ENat.card_eq_coe_fintype_card])
  refine le_trans ?_ (hh.trans (by exact_mod_cast (show l ≤ N by omega)))
  exact encard_mono (fun _ h ↦ h.1.resolve_left h.2)

#print axioms model
#print axioms cost
#print axioms transforms
#print axioms minimum_on_level
#print axioms ranges

end DefinableGradient.Polar.Exclusion
