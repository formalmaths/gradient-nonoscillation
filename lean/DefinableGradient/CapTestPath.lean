module

public import DefinableGradient.CapTestGraph
public import DefinableGradient.NoReturnEnergy

/-! # Simultaneous physical and polar derivatives along the path -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Decision
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

open Polar

open Polar.Comparison

/-- Lemma 5.10(ii) (lem:cap-tests, eq:cap-path). The physical chain
rule, followed by the positive definiteness of the metric. -/
theorem physical_rate {t} (ht : t ∈ times B.C B.O) :
    deriv B.C.energy t = -⟪B.C.X (B.C.x t),
      toEuclideanLin (B.C.M (B.C.x t)) (B.C.X (B.C.x t))⟫ ∧ deriv B.C.energy t ≤ 0 := by
  have hu := B.C.time.domain B.C.visits.1 ht.1.1
  have hd := Barrier.NoReturn.loss_derivative B.C.toNormal hu
  have he : HasDerivAt B.C.energy (-Barrier.NoReturn.loss B.C.toNormal t) t := by
    exact hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (neg_neg (B.C.energy u)).symm)
  rw [he.deriv]
  have h : deriv B.C.x t = B.C.X (B.C.x t) := (B.C.flow.flow _ hu).deriv
  change -⟪deriv B.C.x t,toEuclideanLin (B.C.M (B.C.x t)) (deriv B.C.x t)⟫ = _ ∧
    -⟪deriv B.C.x t,toEuclideanLin (B.C.M (B.C.x t)) (deriv B.C.x t)⟫ ≤ 0
  rw [h]
  refine ⟨rfl,neg_nonpos.mpr ?_⟩
  have hg := (B.C.flow.metric _ (B.C.flow.domain (B.C.flow.range hu))).2
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact hg.posSemidef.dotProduct_mulVec_nonneg _

/-- Lemma 5.10(ii) (lem:cap-tests, eq:cap-path). Use both velocity
components from 4.7 and the tangency identity to insert the projection. -/
theorem path_rates {G} (hG : G ∈ B.graphs) {t} (ht : t ∈ times B.C B.O) :
    deriv B.C.energy t = B.rate (B.C.Q t) (B.C.ω t) ∧ B.rate (B.C.Q t) (B.C.ω t) ≤ 0 ∧
    deriv (G ∘ B.C.Q) t = fderiv ℝ G (B.C.Q t) (B.L.Y (B.C.Q t,B.C.ω t)) := by
  obtain ⟨hp,_,hc⟩ := path_smooth B.C
  have hd := (hc.contDiffAt (hp.mem_nhds ht.1)).differentiableAt one_ne_zero
  have hq : HasDerivAt B.C.Q (deriv B.C.Q t) t := hd.fst.hasDerivAt
  have hω : HasDerivAt B.C.ω (deriv B.C.ω t) t := hd.snd.hasDerivAt
  have hs := (path_values B.C B.L ht.1).1
  have hf := ((potential B.C B.L).1.contDiffAt
    ((disk_open B.C).2.mem_nhds hs.1)).differentiableAt one_ne_zero
  have hg := ((graph_data B hG).1.contDiffAt (B.base.2.1.mem_nhds ht.2)).differentiableAt
    one_ne_zero
  have he : B.C.energy =ᶠ[𝓝 t] B.L.f ∘ (fun b ↦ (B.C.Q b,B.C.ω b)) :=
    (hp.eventually_mem ht.1).mono fun _ h ↦ (path_values B.C B.L h).2
  have hh := ((hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hω)).congr_of_eventuallyEq he).deriv
  have hpath := path_derivative B.C B.L ht.1
  have hZ := (tangency B.C B.L _ hs).1
  have hzero := orthogonal _ (B.L.Z (B.C.Q t,B.C.ω t)) hs.2
  rw [hZ] at hzero
  have hr : deriv B.C.energy t = B.rate (B.C.Q t) (B.C.ω t) := by
    rw [hh,hpath,DiskMetric.direction hf,Sections.rate,(B.L.gradients _ hs).1,
      (B.L.gradients _ hs).2,Polar.project,inner_sub_left,real_inner_smul_left,hzero,
      mul_zero,sub_zero,inner_gradient_left,inner_gradient_left]
  refine ⟨hr,hr.ge.trans (physical_rate B ht).2,?_⟩
  rw [(hg.hasFDerivAt.comp_hasDerivAt t hq).deriv,(Prod.mk.inj hpath).1]

#print axioms physical_rate
#print axioms path_rates

end DefinableGradient.Bands.Decision
