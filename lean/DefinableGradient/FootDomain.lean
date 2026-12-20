module

public import DefinableGradient.DiskEstimates
public import DefinableGradient.ClearanceOriginal
public import DefinableGradient.WidthFrame
public import DefinableGradient.FreezeOriginal

/-! # The two-width clearance domain and the rescaled disk equation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual), the initial base 𝒰. -/
def base := {y ∈ C.U | 2 * C.a y < C.δ y}

/-- Lemma 3.13 (nri:glorder:dual), the enlarged open disk 𝒵. -/
def enlarged : Set (Point C.k) := Metric.ball 0 (C.K + 2)

/-- Lemma 3.13 (nri:glorder:dual), the closed displacement ball 𝒫. -/
def closedUnit : Set (Point C.m) := Metric.closedBall 0 1

/-- Lemma 3.13 (nri:glorder:dual), the open displacement ball 𝒬. -/
def displacements : Set (Point C.m) := Metric.ball 0 2

/-- Lemma 3.13 (nri:glorder:dual), group the two parameters before
the last variable in the implicit equation. -/
def box := (base C ×ˢ enlarged C) ×ˢ displacements C

/-- Lemma 3.13 (nri:glorder:dual), u = y + a(y)s. -/
def shift (y s : Point C.m) := y + C.a y • s

/-- Lemma 3.13 (nri:glorder:dual), the rescaled equation f. -/
def residual (p : (Point C.m × Point C.k) × Point C.m) :=
  C.𝓡 (ι (p.1.1,p.1.2,shift C p.1.1 p.2))

/-- Lemma 3.13 (nri:glorder:dual), the scaled chord 𝔴. -/
def chord (p : (Point C.m × Point C.k) × Point C.m) :=
  C.𝓦 (ι (p.1.1,p.1.2,shift C p.1.1 p.2))

/-- Lemma 3.13 (nri:glorder:dual). Use the strict
frontier clearance of Lemma 3.8(ii) at radius two. -/
theorem domain :
    base C ∈ C.family ∧ IsOpen (base C) ∧
    ∀ y ∈ base C, ∀ s ∈ displacements C, shift C y s ∈ C.U := by
  have hu : C.U ∈ C.family := by
    refine ⟨Subset.rfl,C.base.2,C.time.upward C.visits.1 ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
    exact fun t ht ↦ ⟨ht,(C.tube.1 (C.coords t ht).1).1⟩
  obtain ⟨hm,hs⟩ := C.toWidth.cleared_balls two_pos hu
  have he : base C = {y ∈ C.U | 2 * C.a y < Metric.infDist y (frontier C.U)} := by
    ext y
    simp only [base,mem_ofPred_eq]
    exact and_congr_right fun hy ↦ by
      rw [(C.toNormal.distance_frontier C.avoidsOrigin C.collar hy).1]
  rw [he]
  refine ⟨hm,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,ht⟩
    have ha := C.width.1.continuousOn.continuousAt (C.base.1.mem_nhds hy)
    have hd := (Metric.continuous_infDist_pt (frontier C.U)).continuousAt (x := y)
    exact Filter.inter_mem (C.base.1.mem_nhds hy)
      ((continuousAt_const.mul ha).eventually_lt hd ht)
  · intro y hy s hs'
    apply (hs hy).2
    have hp := C.width.2.1 _ hy.1
    have hh : ‖s‖ < 2 := by simpa only [displacements,Metric.mem_ball,dist_zero_right] using hs'
    rw [Metric.mem_closedBall,dist_eq_norm,shift,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hh.le hp.le

/-- Lemma 3.13 (nri:glorder:dual), open product for the chain rule. -/
theorem open_box : IsOpen (box C) :=
  ((domain C).2.1.prod Metric.isOpen_ball).prod Metric.isOpen_ball

#print axioms domain
#print axioms open_box

end DefinableGradient.NormalChart.Foot
