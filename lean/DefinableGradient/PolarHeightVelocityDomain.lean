module

public import DefinableGradient.PolarHeightWalls
public import DefinableGradient.VisitTollVelocity

/-! # Recovering the observation from the physical state -/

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

/-- Theorem 4.8 (nri:polar, eq:polar-sign). Recover the polar point
from physical position using the inverse chart. -/
def projection (x : Point (dim C.m C.k)) :=
  concatenate (C.invΦ x).1 (singletonCoord ‖(C.invΦ x).2‖)

/-- Theorem 4.8 (nri:polar, eq:polar-sign). The domain where the
observation and physical vector field are both defined. -/
def region (E : Set (Point (C.m + 1))) := C.Ω ∩ (C.V ∩ projection C ⁻¹' E)

/-- Theorem 4.8 (nri:polar, eq:polar-sign). Q agrees with the
projection along the path and the observation is C¹ on ℒ. -/
theorem observation (ho : IsOpen E) (hl : ContDiffOn ℝ 1 l E) :
    IsOpen (times C E) ∧ times C E ⊆ C.J ∧ ContDiffOn ℝ 1 (l ∘ C.Q) (times C E) ∧
    ∀ t ∈ times C E, C.x t ∈ region C E ∧ projection C (C.x t) = C.Q t := by
  obtain ⟨hp,_,hc⟩ := Comparison.path_smooth C
  have hq : ContDiffOn ℝ 1 C.Q C.positiveTimes := hc.fst
  have hj : times C E ⊆ C.J := fun _ h ↦ C.time.domain C.visits.1 h.1.1
  refine ⟨hq.continuousOn.isOpen_inter_preimage hp ho,hj,
    hl.comp (hq.mono inter_subset_left) (fun _ h ↦ h.2),?_⟩
  intro t ht
  have he : projection C (C.x t) = C.Q t := by
    rw [projection,← (C.coords t ht.1.1).2,Data.Q,(C.radii.2.2 t ht.1.1).2]
  have hv : C.x t ∈ C.V := (show t ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht.1.1).2
  exact ⟨⟨C.flow.range (hj ht),hv,by rw [mem_preimage,he]; exact ht.2⟩,he⟩

/-- Theorem 4.8 (nri:polar, eq:polar-sign). Differentiate the
normal norm only where positivity follows from membership in E. -/
theorem region_data (hE : E ∈ family C) (ho : IsOpen E) :
    IsOpen (region C E) ∧ MapsTo (projection C) (region C E) E ∧
    ContDiffOn ℝ 1 (projection C) (region C E) := by
  have hc := C.chart.2.1
  have hπ : ContinuousOn (projection C) C.V :=
    (unpack C.m 1).symm.continuous.comp_continuousOn
      (hc.fst.continuousOn.prodMk
        (Barrier.scalarIsometry.continuous.comp_continuousOn hc.snd.continuousOn.norm))
  refine ⟨C.flow.openDomain.inter (hπ.isOpen_inter_preimage C.openV ho),fun _ h ↦ h.2.2,?_⟩
  have hn : ∀ x ∈ region C E, (C.invΦ x).2 ≠ 0 := by
    intro x hx
    have h := (PolarTests.point_mem C _ _).mp (hE.1.1 hx.2.2)
    exact norm_pos_iff.mp h.2
  have hs : region C E ⊆ C.V := inter_subset_right.trans inter_subset_left
  exact (unpack C.m 1).symm.contDiff.comp_contDiffOn
    ((hc.fst.mono hs).prodMk (Barrier.scalarIsometry.contDiff.comp_contDiffOn
      ((hc.snd.mono hs).norm ℝ hn)))

#print axioms projection
#print axioms region
#print axioms observation
#print axioms region_data

end DefinableGradient.Polar.Height
