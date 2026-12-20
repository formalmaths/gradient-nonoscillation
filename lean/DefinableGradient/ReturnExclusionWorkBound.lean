module

public import DefinableGradient.ReturnExclusionWorkRow

/-! # The component bounds from the radial work estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable (D : DiskVisits)
local notation "μ" => D.m + 1
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
local notation "u₀" => Lift.Annulus.quotient D.a
variable {W : Set (Point D.m)} {q : ℕ+} {Z : Point D.m → Point q}
    {O : Set (Point (D.m + 1))} {a : Point (D.m + 1) → ℝ}
    {g L : Point (D.m + 1) → Mat (D.m + 1)} {κ γ b ρ : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-work-rows). The scalar
radius varies through the open interval of the anchored disk at
every point of the closed comparison interval. -/
theorem work_radial_diff {x : Point D.m} {R : ℝ} (hx : x ∈ D.W) (hr : R ∈ 𝔸) :
    DifferentiableAt ℝ (fun r ↦ D.ζ (x, r)) R := by
  have hi := Return.DiskWork.radius_mem D.toAnchored hr
  have ho : IsOpen D.I := by rw [D.interval]; exact isOpen_Ioo
  have hn := (D.baseW.2.prod ho).mem_nhds (show (x,R) ∈ D.W ×ˢ D.I from ⟨hx,hi⟩)
  have hd := ((Central.radial_regular D.toAnchored Subset.rfl).contDiffAt hn).differentiableAt
    (by norm_num)
  exact hd.comp R ((differentiableAt_const x).prodMk differentiableAt_id)

/-- Proposition 6.8 (prop:return, eq:return-work-rows). Substitute
the two metric blocks into the estimate of Lemma 6.5. Divide by the
positive label derivative and bound each row by the vector norm. -/
theorem work_row_bound {F : Point μ × ℝ → ℝ} {z : Point D.m × ℝ} {s K : ℝ}
    (hr : a (Cap.pair z) = Lift.last (Cap.pair z))
    (hg : (g (Cap.pair z))⁻¹ = diskDiag (D.g (Lift.base (Cap.pair z)))⁻¹ (1 : Mat 1))
    (hz : 0 < Lift.last (Cap.pair z))
    (hd : DifferentiableAt ℝ (fun y ↦ F (y, s)) (Cap.pair z))
    (hp : 0 < deriv (fun r ↦ F (Cap.pair z, r)) s)
    (h : z.2 * ‖toEuclideanLin (L (Cap.pair z)) (liftedField D.g
      (fun p ↦ F (Cap.pair p.1, p.2)) z s)‖ ≤ K * deriv (fun r ↦ F (Cap.pair z, r)) s) :
    ∀ i, |workRow a g L F i (Cap.pair z) s| ≤ K := by
  have hb : Lift.base (Cap.pair z) = z.1 := (Lift.Annulus.projections _ _).1
  have ht : Lift.last (Cap.pair z) = z.2 := (Lift.Annulus.projections _ _).2
  rw [liftedField,work_gradient hd] at h
  intro i
  rw [workRow,Lift.row,hr,hg,hb,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    abs_mul,abs_of_pos hz,← Real.norm_eq_abs]
  refine le_trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) hz.le) ?_
  rw [ht]
  exact h

#print axioms work_radial_diff
#print axioms work_row_bound

/-- Proposition 6.8 (prop:return, eq:return-work-rows). Pull back
one of the finitely many bands and apply the work criterion at the
given radius, including both endpoints of the closed intervals. -/
theorem work_rows {F : Point μ × ℝ → ℝ} {k : Point D.m × ℝ → ℝ}
    {Y : Set (Point D.m)} {K : ℝ}
    (hO : O ⊆ Lift.cylinder W (Ioi 0)) (ho : IsOpen O)
    (hm : ∀ y ∈ O, a y = Lift.last y ∧
      (g y)⁻¹ = diskDiag (D.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hF : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ρ))
    (hp : ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s)
    (hy : Y ⊆ D.W)
    (hw :
      let u := fun x : Point D.m × ℝ ↦ (D.a x.1)⁻¹ * x.2
      let H := fun x : (Point D.m × ℝ) × ℝ ↦ F (Cap.pair x.1,x.2)
      ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ z ∈ (@Cap.pair D.m ⁻¹' O) ∩ u ⁻¹' 𝕍, ∀ s ∈ Ioo 0 ρ,
        z = D.ζ (x, r) → 1 ≤ γ * k (x,H (z, s)) * deriv (fun t ↦ H (z, t)) s →
        |fderiv ℝ (fun w ↦ H (w, s)) z (deriv (fun t ↦ D.ζ (x, t)) r)| ≤
          γ * deriv (fun t ↦ H (z, t)) s →
        z.2 * ‖toEuclideanLin (L (Cap.pair z)) (liftedField D.g H z s)‖ ≤
          K * deriv (fun t ↦ H (z, t)) s) :
    ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ s ∈ Ioo 0 ρ,
      y = Cap.pair (D.ζ (x, r)) → 1 ≤ γ * k (x,F (y, s)) * deriv (fun t ↦ F (y, t)) s →
      |fderiv ℝ (fun w ↦ F (w, s)) y (deriv (fun t ↦ Cap.pair (D.ζ (x, t))) r)| ≤
        γ * deriv (fun t ↦ F (y, t)) s →
      ∀ i, |workRow a g L F i y s| ≤ K := by
  rintro x hx r hr _ hz s hs rfl hk hd
  let z := D.ζ (x, r)
  have h₁ := (hF.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds
    (show (Cap.pair z,s) ∈ O ×ˢ Ioo 0 ρ from ⟨hz.1,hs⟩))).differentiableAt (by norm_num)
  have hf : DifferentiableAt ℝ (fun y ↦ F (y, s)) (Cap.pair z) :=
    h₁.comp (Cap.pair z) (differentiableAt_id.prodMk (differentiableAt_const s))
  obtain ⟨ha,hg⟩ := hm _ hz.1
  apply work_row_bound D ha hg (hO hz.1).2 hf (hp _ hz.1 _ hs)
  have hu : (D.a z.1)⁻¹ * z.2 ∈ 𝕍 := by
    have h : (D.a (Lift.base (Lift.pair z.1 z.2)))⁻¹ * Lift.last (Lift.pair z.1 z.2) ∈ 𝕍 :=
      hz.2
    rw [(Lift.Annulus.projections _ _).1,(Lift.Annulus.projections _ _).2] at h
    exact h
  refine hw x hx r hr z ⟨hz.1,hu⟩ s hs rfl hk ?_
  have he := work_radial hf (work_radial_diff D (hy hx) hr)
  exact (congrArg abs he).trans_le hd

#print axioms work_rows


end DefinableGradient.Polar.Exclusion
