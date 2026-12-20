module

public import DefinableGradient.CapSignImplicit

/-! # Differentiating the implicit trajectory label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Downward
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {s : ℝ}
  {z : Point D.C.k}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "∂s" => deriv (fun r ↦ D.F (y,r)) s
local notation "Jσ" => jacobian (fun x ↦ D.σ (x, s)) y

/-- Lemma 5.13 (nri:cap:sign, eq:cap-label-path).
Split the differential of F in the path and interior section calculations. -/
theorem split (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius) (v : Point μ) (r : ℝ) :
    fderiv ℝ D.F (y,s) (v,r) = fderiv ℝ (fun x ↦ D.F (x, s)) y v + ∂s * r := by
  have hd := (D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
    (show (y,s) ∈ D.O ×ˢ Ioo 0 D.radius from ⟨(Square.domain D hy).1,hs⟩))).differentiableAt
      (by norm_num)
  calc
    _ = fderiv ℝ D.F (y,s) ((v,0) + r • ((0,1) : Point μ × ℝ)) := by
      congr 1
      ext <;> simp
    _ = _ := by
      rw [map_add,map_smul,Levels.EnergyBands.at_fixed hd,Levels.EnergyBands.vertical hd,
        smul_eq_mul,mul_comm r]

/-- Lemma 5.13 (nri:cap:sign, eq:cap-label-path).
The path is admissible at c. Differentiate the implicit identity and
use the polar velocities and the physical rate from Lemma 5.10. -/
theorem trajectory (hy : y ∈ D.B) (hs : s ∈ Ioo 0 D.radius)
    {l : Point D.C.k → ℝ}
    (hl : ∀ z ∈ D.cap ∩ D.dirs y, ∂s * l z =
      D.rate y z - fderiv ℝ (fun x ↦ D.F (x, s)) y (D.L.Y (y, z)))
    {c : ℝ} (hc : c ∈ times D.C {y}) (hω : D.C.ω c ∈ D.cap)
    (he : D.C.energy c = D.F (y, s)) :
    ∃ J ⊆ times D.C D.O, IsOpen J ∧ J.OrdConnected ∧ c ∈ J ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ J ∧ MapsTo θ J (Ioo 0 D.radius) ∧ θ c = s ∧
      (∀ r ∈ J, D.C.energy r = D.F (D.C.Q r, θ r)) ∧ deriv θ c = l (D.C.ω c) := by
  have ho := (Square.domain D hy).1
  have hq : D.C.Q c = y := hc.2
  obtain ⟨hz,hf⟩ := Comparison.path_values D.C D.L hc.1
  rw [hq] at hz hf
  have hl' := hl (D.C.ω c) ⟨hω,hz⟩
  obtain ⟨J,hJ,hopen,hconn,hcJ,θ,hθ,hm,hsθ,hE⟩ := implicit_label D hy hs hc he
  refine ⟨J,hJ,hopen,hconn,hcJ,θ,hθ,hm,hsθ,hE,?_⟩
  obtain ⟨hp,_,hpath⟩ := Comparison.path_smooth D.C
  have hQ : ContDiffOn ℝ 1 D.C.Q D.C.positiveTimes := hpath.fst
  have hQ' := ((hQ.contDiffAt (hp.mem_nhds hc.1)).differentiableAt one_ne_zero).hasDerivAt
  have hθ' := ((hθ.contDiffAt (hopen.mem_nhds hcJ)).differentiableAt one_ne_zero).hasDerivAt
  have hF : DifferentiableAt ℝ D.F (D.C.Q c, θ c) := by
    rw [hq,hsθ]
    exact (D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
      ⟨ho,hs⟩)).differentiableAt (by norm_num)
  have heq : D.C.energy =ᶠ[𝓝 c] D.F ∘ (fun r ↦ (D.C.Q r,θ r)) :=
    (hopen.eventually_mem hcJ).mono hE
  have hh := ((hF.hasFDerivAt.comp_hasDerivAt c (hQ'.prodMk hθ')).congr_of_eventuallyEq heq).deriv
  have hg : D.E 0 ∈ D.graphs := Or.inr ⟨0,mem_insert _ _,rfl⟩
  have hr := ((decisions_original D.toSections).2 _ hg c (hJ hcJ)).1
  have hv := (Prod.mk.inj (Comparison.path_derivative D.C D.L hc.1)).1
  rw [hr,hv,hq,hsθ,split D hy hs] at hh
  apply mul_left_cancel₀ (slope D hy hs).1.ne'
  rw [hl',hh,add_sub_cancel_left]

#print axioms split
#print axioms trajectory

end DefinableGradient.Bands.Downward
