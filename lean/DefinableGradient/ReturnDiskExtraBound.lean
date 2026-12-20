module

public import DefinableGradient.ReturnDiskExtraProduct

/-! # Payment for the two derivatives of the extra list -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Anchored) {q : ℕ} {Z : Point C.m → Point q} {W N : Set (Point C.m)}
    {y : Point C.m} {R ε : ℝ}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, nri:extra). Split the derivative of
the additional observations into horizontal and radial contributions. -/
theorem extra_split (hp : DifferentiableAt ℝ (extra C Z) (y, R)) (v : Point C.m × ℝ) :
    ‖fderiv ℝ (extra C Z) (y, R) v‖ ≤ ‖fderiv ℝ (fun x ↦ extra C Z (x, R)) y v.1‖ +
      |v.2| * ‖deriv (fun r ↦ extra C Z (y, r)) R‖ := by
  let L := fderiv ℝ (extra C Z) (y,R)
  have hh := hp.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const R y))
  have h₁ : fderiv ℝ (fun x ↦ extra C Z (x,R)) y v.1 = L (v.1,0) :=
    DFunLike.congr_fun hh.fderiv v.1
  have h₂ : deriv (fun r ↦ extra C Z (y,r)) R = L (0,1) :=
    (hp.hasFDerivAt.comp_hasDerivAt R
      ((hasDerivAt_const R y).prodMk (hasDerivAt_id' R))).deriv
  have hv : v = (v.1,(0 : ℝ)) + v.2 • ((0 : Point C.m),(1 : ℝ)) := by
    ext <;> simp
  have he : L v = L (v.1,0) + v.2 • L (0,1) := by
    calc
      _ = _ := congrArg L hv
      _ = _ := by rw [map_add,map_smul]
  change ‖L v‖ ≤ _
  rw [h₁,h₂,he]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs])

/-- Lemma 6.5 (lem:return-work, nri:extra). Combine the two projections
by the triangle inequality and pay the radial error twice using the
uniform smallness estimate with ε/2. -/
theorem extra_directional {l : ℕ+} {χ : Point C.m → Point l}
    (hy : y ∈ C.W) (hr : R ∈ 𝓘)
    (hp : DifferentiableAt ℝ (extra C Z) (y, R))
    (hb : ∀ c, ‖fderiv ℝ (fun u ↦ extra C Z (u, R)) y c‖ ≤
      4 * C.m * Real.sqrt (q + 1 : ℝ) * ‖fderiv ℝ χ y c‖)
    (hs : ‖deriv (fun s ↦ extra C Z (y, s)) R‖ +
      |extra C Z (y, R) (Fin.last q) - 1| ≤ ε / 2)
    (v : Point C.m × ℝ) :
    ‖fderiv ℝ (Z ∘ diskFoot C) (y, R) v‖ +
      |fderiv ℝ ((fun z : Point C.m × ℝ ↦ (C.a z.1)⁻¹ * z.2) ∘ C.ζ) (y, R) v - v.2| ≤
    8 * C.m * Real.sqrt (q + 1 : ℝ) * ‖fderiv ℝ χ y v.1‖ + ε * |v.2| := by
  have h₁ := first_extra C hp v
  have h₂ := extra_split C hp v
  let d := fderiv ℝ (extra C Z) (y,R) v
  have h₃ : |R * d (Fin.last q)| ≤ ‖d‖ := by
    rw [abs_mul,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/2).trans hr.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (PiLp.norm_apply_le d _)
  rw [last_extra C hy hr hp v]
  refine (add_le_add h₁ (abs_add_le _ _)).trans ?_
  rw [abs_mul (extra C Z (y,R) (Fin.last q) - 1)]
  unfold d at h₃
  have h₄ := mul_le_mul_of_nonneg_right hs (abs_nonneg v.2)
  have h₅ := mul_nonneg (abs_nonneg (extra C Z (y,R) (Fin.last q) - 1)) (abs_nonneg v.2)
  linarith only [h₂,h₃,h₄,h₅,hb v.1]

#print axioms extra_split
#print axioms extra_directional

end DefinableGradient.Return.DiskWork
