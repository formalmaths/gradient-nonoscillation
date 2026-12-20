module

public import DefinableGradient.VisitTollOriginal
public import DefinableGradient.DiskRowsOriginal
public import DefinableGradient.DiskMetricConcat
public import DefinableGradient.JetEnergy

/-! # The pulled physical field on disk visits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work, eq:s3-pulled). Pull X back by the derivative
of the specified inverse chart. -/
def pulled (w : Point C.m × Point C.k) :=
  fderiv ℝ C.invΛ (C.Λ w) (C.X (C.Λ w))

/-- Lemma 3.41 (lem:s3-work, eq:s3-pulled), the normalized vertical gradient. -/
def vertical (w : Point C.m × Point C.k) :=
  (C.a w.1)⁻¹ • gradient (fun z ↦ C.H (w.1,z)) w.2

/-- Lemma 3.41 (lem:s3-work, eq:s3-pulled), regularity on the entire
disk product via its physical placement and the given lift. -/
theorem regular : ContDiffOn ℝ 2 C.Λ (C.W ×ˢ C.D) :=
  ((ProfileJet.regular C.toDisk).2.comp (ProfileJet.lift_regular C.toAnchored).2
    C.lift.1).congr (fun _ hw ↦ (ProfileJet.lift_data C.toAnchored hw).2.2.symm)

/-- Lemma 3.41 (lem:s3-work, eq:s3-pulled, eq:s3-work-field).
Differentiate the chart identities on the two open domains. This identifies
the inverse derivative in both directions. -/
theorem pulled_iff {w} (hw : w ∈ C.W ×ˢ C.D) (v : Point C.m × Point C.k) :
    v = pulled C w ↔ fderiv ℝ C.Λ w v = C.X (C.Λ w) := by
  have ho := (ProfileJet.lift_regular C.toAnchored).1
  have hm : C.Λ w ∈ C.Λ '' (C.W ×ˢ C.D) := mem_image_of_mem _ hw
  have he := C.inverse.2.1 hw
  have hd := ((regular C).contDiffAt (ho.mem_nhds hw)).differentiableAt (by norm_num)
  have hi := (C.inverse.2.2.2.contDiffAt (C.images.2.mem_nhds hm)).differentiableAt
    (by norm_num)
  constructor
  · rintro rfl
    have heq : C.Λ ∘ C.invΛ =ᶠ[𝓝 (C.Λ w)] id := by
      filter_upwards [C.images.2.mem_nhds hm] with x hx
      obtain ⟨u,hu,rfl⟩ := hx
      rw [Function.comp_apply,C.inverse.2.1 hu,id_eq]
    have hd' : DifferentiableAt ℝ C.Λ (C.invΛ (C.Λ w)) := he.symm ▸ hd
    have h := ((hd'.hasFDerivAt.comp _ hi.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
      (hasFDerivAt_id _)
    rw [he] at h
    exact DFunLike.congr_fun h (C.X (C.Λ w))
  · intro h
    have heq : C.invΛ ∘ C.Λ =ᶠ[𝓝 w] id := by
      filter_upwards [ho.mem_nhds hw] with u hu using C.inverse.2.1 hu
    have hh := ((hi.hasFDerivAt.comp _ hd.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
      (hasFDerivAt_id _)
    rw [pulled,← h]
    exact (DFunLike.congr_fun hh v).symm

#print axioms pulled
#print axioms vertical
#print axioms regular
#print axioms pulled_iff

end DefinableGradient.Visits.DiskWork
