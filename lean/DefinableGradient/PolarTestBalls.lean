module

public import DefinableGradient.ExteriorCutsOriginal

/-! # Persistence of base tests on polar balls -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-base-ball). The closed ball
K at the current radial scale. -/
def ball (t p : ℝ) := Metric.closedBall (C.B t) (p * C.ρ t)

/-- Lemma 4.4 (lem:polar-type, eq:polar-base-ball). If a ball leaves
the base test, a segment meets its frontier, contradicting clearance.
The empty frontier case needs no clearance test. -/
theorem base_ball (hO : O ∈ C.baseFamily) (hp : 0 < p) :
    {t ∈ C.positiveTimes | ball C t p ⊆ O} ∈ C.exterior := by
  have h := (exterior_original C).1
  have hB := h.1.inter h.2.2.1 (h.2.1 hO.2.2)
  by_cases hn : (frontier O).Nonempty
  · have hw := TransferBase.frontier_wall hO.2.1 hn
    have hl := h.2.1 (C.clearance _ hw p⁻¹ (inv_pos.mpr hp))
    refine h.1.upward (h.1.inter hB hl) ?_ (fun _ ht ↦ h.1.domain h.2.2.1 ht.1)
    rintro t ⟨⟨ht,_,ho⟩,_,hle⟩
    refine ⟨ht,?_⟩
    intro b hb
    by_contra he
    obtain ⟨z,hz,hd⟩ := TransferBase.crossing (U := O) (u := C.B t) (v := b)
      (fun h' ↦ he (h'.mp ho))
    dsimp only at hle
    rw [← (C.radii.2.2 t ht.1).2,lt_inv_mul_iff₀ hp] at hle
    exact hle.not_ge ((Metric.infDist_le_dist_of_mem hz).trans
      (hd.trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hb)))
  · refine h.1.upward hB ?_ (fun _ ht ↦ h.1.domain h.2.2.1 ht.1)
    rintro t ⟨ht,_,ho⟩
    refine ⟨ht,?_⟩
    intro b _
    by_contra he
    obtain ⟨z,hz,_⟩ := TransferBase.crossing (U := O) (u := C.B t) (v := b)
      (fun h' ↦ he (h'.mp ho))
    exact hn ⟨z,hz⟩

/-- Lemma 4.4 (lem:polar-type, eq:polar-slope and eq:polar-test).
Take finitely many simultaneous exterior restrictions. This includes
the case of no coordinate or no cylinder graph. -/
theorem common {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, {t ∈ C.positiveTimes | P i t} ∈ C.exterior) :
    {t ∈ C.positiveTimes | ∀ i, P i t} ∈ C.exterior := by
  classical
  have ht := (exterior_original C).1
  have hfinite (F : Finset ι) :
      {t ∈ C.positiveTimes | ∀ i ∈ F, P i t} ∈ C.exterior := by
    induction F using Finset.induction_on with
    | empty => simpa using ht.2.2.1
    | @insert i F _ ih =>
      refine ht.1.upward (ht.1.inter (h i) ih) ?_ (fun _ h ↦ ht.1.domain ht.2.2.1 h.1)
      intro t h
      exact ⟨h.1.1,by simpa using And.intro h.1.2 h.2.2⟩
  let _ := Fintype.ofFinite ι
  simpa using hfinite Finset.univ

#print axioms ball
#print axioms base_ball
#print axioms common

end DefinableGradient.Excursions.PolarTests
