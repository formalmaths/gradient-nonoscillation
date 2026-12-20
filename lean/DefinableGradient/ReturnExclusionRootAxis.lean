module

public import DefinableGradient.ReturnExclusionRootChart
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the radial foot and placement on the open axis -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Levels Choice EnergyBands Return.DiskWork
variable (A : Anchored) {y : Point A.m} {R : ℝ}

/-- Proposition 6.8 (prop:return), eq:return-chart. The radial
foot is definable on the full interval (-2,2) of the unit disk. -/
theorem foot_graph :
    Cap.DefGraph A.S (A.W ×ˢ A.I) (diskFoot A) := by
  apply graph_iff.mpr
  let m := A.m
  let x := fun t ↦ readPair (fstCoord (m+1) m t)
  have hx : Tuple (fun t ↦ (x t).1) := fun i ↦ first (m+1) m (i.castAdd 1)
  have hr : Term (fun t ↦ (x t).2) := first (m+1) m ((0 : Fin 1).natAdd m)
  have hv : Tuple (fun t ↦ (x t).2 • A.e) := fun i ↦ hr.mul (Formula.const (A.e i))
  have hI : Convex ℝ A.I := by rw [A.interval]; exact convex_Ioo _ _
  have hf := graph (Rows.packed_def A.foot.2.2) (Nat.add_pos_left (Nat.succ_pos m) _)
    (Nat.add_pos_left A.positiveDim _) (hx.cat hv) (second (m+1) m)
  simp only [Rows.packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat] at hf
  apply map_of_test
  apply iff_test ((hr.inSet A.S hI).conj hf)
  intro t
  constructor
  · rintro ⟨hr',⟨hy,_⟩,he⟩
    exact ⟨⟨x t,⟨hy,hr'⟩,pair_read _⟩,he⟩
  · rintro ⟨⟨z,hz,he⟩,hf'⟩
    have hu : x t ∈ A.W ×ˢ A.I := by unfold x; rw [← he,read_pair]; exact hz
    exact ⟨hu.2,⟨hu.1,DiskRows.in_disk A hu.2⟩,hf'⟩

#print axioms foot_graph

/-- Proposition 6.8 (prop:return), eq:return-chart and eq:return-sides.
Express θ by the radial foot and recover the fixed unit value. -/
theorem chart_sides (ha : ∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e))
    (hy : y ∈ A.W) :
    diskFoot A (y, 1) = y ∧ ∀ z ∈ A.D,
      A.θ (y, z) = (diskFoot A (y, ‖z‖), A.a y • z) ∧
      SignType.sign (A.a y * ‖z‖ - A.a (diskFoot A (y, ‖z‖))) = SignType.sign (‖z‖ - 1) := by
  have he : A.e ∈ A.D := by
    rw [A.disk,Metric.mem_ball,dist_zero_right,Foot.axis_norm]
    linarith [A.hK]
  refine ⟨?_,fun z hz ↦ ?_⟩
  · change A.b (y,(1 : ℝ) • A.e) = y
    rw [one_smul]
    exact (A.anchor y hy _ he).1 (Foot.axis_norm _)
  · change _ = (A.b (y,‖z‖ • A.e),_) ∧ _ = _
    unfold diskFoot
    rw [← ha y hy z hz]
    exact ⟨(A.lift.2.2 y hy z hz).2,(A.anchor y hy z hz).2⟩

#print axioms chart_sides

/-- Proposition 6.8 (prop:return), eq:return-unit. Multiplication by
the positive reciprocal width preserves the sign. -/
theorem radial_side (hy : y ∈ A.W) (hr : R ∈ A.I) (hp : 0 < R) :
    SignType.sign ((A.a (A.ζ (y, R)).1)⁻¹ * (A.ζ (y, R)).2 - 1) =
      SignType.sign (R - 1) := by
  have hd := DiskRows.in_disk A hr
  have hs := (A.anchor _ hy _ hd).2
  rw [norm_smul,Foot.axis_norm A.toDisk,mul_one,Real.norm_of_nonneg hp.le] at hs
  have hu := A.width.2.1 _ (A.foot.2.1 (show (y,R • A.e) ∈ A.W ×ˢ A.D from ⟨hy,hd⟩))
  rw [A.radial.2 y hy R hr]
  dsimp only
  rw [← hs,show (A.a (A.b (y,R • A.e)))⁻¹ * (A.a y * R) - 1 =
    (A.a (A.b (y,R • A.e)))⁻¹ * (A.a y * R - A.a (A.b (y,R • A.e))) by
      rw [mul_sub,inv_mul_cancel₀ hu.ne'],sign_mul,sign_pos (inv_pos.mpr hu),one_mul]

#print axioms radial_side

/-- Proposition 6.8 (prop:return), injectivity of the radial placement.
Apply injectivity of θ on the disk, then project back from the axis. -/
theorem radial_inj : InjOn A.ζ (A.W ×ˢ A.I) := by
  have h (p) (hp : p ∈ A.W ×ˢ A.I) :
      DiskRows.includeAxis A p ∈ A.W ×ˢ A.D ∧
      A.θ (DiskRows.includeAxis A p) = DiskRows.includeAxis A (A.ζ p) := by
    refine ⟨⟨hp.1,DiskRows.in_disk A hp.2⟩,?_⟩
    change A.θ (p.1,p.2 • A.e) = DiskRows.includeAxis A (A.ζ (p.1,p.2))
    rw [(A.lift.2.2 _ hp.1 _ (DiskRows.in_disk A hp.2)).2,A.radial.2 _ hp.1 _ hp.2]
    exact Prod.ext rfl (mul_smul _ _ _).symm
  intro p hp q hq he
  have hu := A.inj.1 (h p hp).1 (h q hq).1 (by rw [(h p hp).2,(h q hq).2,he])
  exact (DiskRows.project_include A p).symm.trans
    ((congrArg (DiskRows.projectAxis A) hu).trans (DiskRows.project_include A q))

#print axioms radial_inj

/-- Proposition 6.8 (prop:return), definability of the positive-radius
restriction of ζ, with ordered base and final scalar coordinates. -/
theorem radial_def (hk : A.K = 1) :
    Cap.DefGraph A.S (A.W ×ˢ Ioo 0 2) (Cap.pair ∘ A.ζ) := by
  apply graph_iff.mpr
  let m := A.m
  let x := fun t ↦ readPair (fstCoord (m+1) (m+1) t)
  have hx : Tuple (fun t ↦ (x t).1) := fun i ↦ first _ _ (i.castAdd 1)
  have hr : Term (fun t ↦ (x t).2) := first _ _ ((0 : Fin 1).natAdd m)
  have hy : Tuple (fun t ↦ (readPair (last (m+1) (m+1) t)).1) :=
    fun i ↦ second _ _ (i.castAdd 1)
  have ht : Term (fun t ↦ (readPair (last (m+1) (m+1) t)).2) :=
    second _ _ ((0 : Fin 1).natAdd m)
  have hf := Return.Central.radial_test A A.baseW.1.2.1 Subset.rfl
    (Nat.succ_pos _) hx hr hy ht
  apply map_of_test
  apply iff_test ((hr.inSet A.S (convex_Ioo 0 2)).conj hf)
  intro t
  constructor
  · rintro ⟨hr',⟨hy',_⟩,he⟩
    refine ⟨⟨x t,⟨hy',hr'⟩,pair_read _⟩,?_⟩
    exact (pair_read _).symm.trans (congrArg Cap.pair he)
  · rintro ⟨⟨z,hz,he⟩,hf'⟩
    have hu : x t ∈ A.W ×ˢ Ioo 0 2 := by unfold x; rw [← he,read_pair]; exact hz
    refine ⟨hu.2,⟨hu.1,?_⟩,?_⟩
    · rw [A.interval,hk]
      exact ⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩
    · exact (congrArg readPair hf').trans (read_pair _)

#print axioms radial_def

end DefinableGradient.Polar.Exclusion

