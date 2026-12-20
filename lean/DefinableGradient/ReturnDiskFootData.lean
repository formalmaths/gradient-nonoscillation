module

public import DefinableGradient.ReturnCentralRadial
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), additional observations along the disk axis -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

variable (C : Anchored) {W : Set (Point C.m)} {q : ℕ} {Z : Point C.m → Point q}
    {y : Point C.m} {R ε : ℝ}

/-- Lemma 6.5 (lem:return-work), the foot on the distinguished axis. -/
def diskFoot (z : Point C.m × ℝ) := C.b (z.1,z.2 • C.e)

/-- Lemma 6.5 (lem:return-work), the domain where the selected foot
belongs to the observation domain. -/
def extraDomain (W : Set (Point C.m)) := (C.W ×ˢ C.I) ∩ diskFoot C ⁻¹' W

/-- Lemma 6.5 (lem:return-work), eq:return-extra-list. -/
def extra (Z : Point C.m → Point q) (z : Point C.m × ℝ) : Point (q + 1) :=
  concatenate (Z (diskFoot C z)) (singletonCoord (C.a z.1 * (C.a (diskFoot C z))⁻¹))

#print axioms diskFoot
#print axioms extraDomain
#print axioms extra

/-- Lemma 6.5 (lem:return-work), the final coordinate in eq:return-extra-list. -/
theorem extra_last (Z : Point C.m → Point q) (z : Point C.m × ℝ) :
    extra C Z z (Fin.last q) = C.a z.1 * (C.a (diskFoot C z))⁻¹ :=
  Fin.append_right _ _ (0 : Fin 1)

#print axioms extra_last

/-- Lemma 6.5 (lem:return-work), the closed interval of radii is
strictly inside the interval of the anchored disk. -/
theorem radius_mem (hr : R ∈ Icc (1 / 2 : ℝ) 1) : R ∈ C.I := by
  rw [C.interval]
  exact ⟨by linarith [hr.1,C.hK],by linarith [hr.2,C.hK]⟩

#print axioms radius_mem

/-- Lemma 6.5 (lem:return-work), the axis foot lies inside the width ball. -/
theorem foot_ball (hy : y ∈ C.W) (hr : R ∈ C.I) :
    diskFoot C (y,R) ∈ C.U ∧ diskFoot C (y,R) ∈ Metric.closedBall y (1 * C.a y) := by
  obtain ⟨hu,hd⟩ := DiskMetric.root_ball C hy (DiskRows.in_disk C hr)
  exact ⟨hu,by rw [Metric.mem_closedBall,dist_eq_norm,one_mul]; exact hd.le⟩

#print axioms foot_ball

/-- Lemma 6.5 (lem:return-work), the radial foot is C² on the whole cylinder. -/
theorem foot_smooth : ContDiffOn ℝ 2 (diskFoot C) (C.W ×ˢ C.I) :=
  C.foot.1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.smul contDiffOn_const))
    (fun _ h ↦ ⟨h.1,DiskRows.in_disk C h.2⟩)

#print axioms foot_smooth

end DefinableGradient.Return.DiskWork
