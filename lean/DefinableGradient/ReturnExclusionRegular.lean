module

public import DefinableGradient.ReturnExclusionRegularDet
public import DefinableGradient.ReturnExclusionRegularIdentity

/-! # From the regular level count to the radial multiplicity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
variable {ν : Point D.C.k × ℝ} {ξ : Point D.C.m} {h s v : ℝ}
    {R : Point (D.C.m + 1) → Mat (D.C.m + 1)} {E : Mat (D.C.m + 1)}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}
local notation "Z₀" => (Set.ofPred (fun p ↦ (ν, p) ∈ D.attained))
local notation "S₀" => (fun p ↦ S (ν, p))
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))

/-- Proposition 6.8 (prop:return, eq:return-regular-count).
Map v to (v,F(y₀(ξ,v),s)) injectively. The two row identities hold on
a neighborhood, so apply the determinant computation and then the
uniform regular level count with the ith row of E. -/
theorem regular_count {N : ℕ+} {b : ℝ}
    (hN : ∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point ℓ, ∀ s a : ℝ, a ∈ Ioo b (2 * b) →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val)
    (i : Fin ℓ) (ho : IsOpen O)
    (hc : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ν.2))
    (hm : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, (ν, y, F (y, s)) ∈ D.attained)
    (hi : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, 0 < deriv (fun t ↦ F (y, t)) s ∧
      S (ν, y, F (y, s)) = s)
    (hh : 0 < h) (hξ : ξ ∈ D.C.U) (hy : ∀ v ∈ 𝕍, Lift.pair ξ (v * h) ∈ O)
    (hr : ∀ v : ℝ, Lift.pair ξ (v * h) ∈ O →
      R (Lift.pair ξ (v * h)) = E * rowProject (Lift.pair ξ (v * h)))
    (hs : s ∈ Ioo 0 ν.2) {a : ℝ} (ha : a ∈ Ioo b (2 * b)) :
    let g := fun v ↦ workRow D.L.a D.L.gbar R F i (Lift.pair ξ (v * h)) s
    {v ∈ 𝕍 | |g v| = a ∧ deriv g v ≠ 0}.encard ≤ N.val := by
  intro g
  let Y := fun v : ℝ ↦ Lift.pair ξ (v * h)
  let H := fun z : ℝ × ℝ ↦ (Y z.1, z.2)
  let U := H ⁻¹' (O ×ˢ Ioo 0 ν.2) ∩ {z | 0 < z.1}
  let P := F ∘ H
  let G := fun z : ℝ × ℝ ↦ workRow D.L.a D.L.gbar R F i (Y z.1) z.2
  let X := rowDomain D S ν h ξ
  let t := fun p : ℝ × ℝ ↦ S (ν, Y p.1, p.2)
  let w : Point ℓ := WithLp.toLp 2 (E i)
  let f := rowValue D S ν h ξ w
  have hl : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ (ξ, z.1 * h)) :=
    contDiff_const.prodMk (contDiff_fst.mul contDiff_const)
  have hH : ContDiff ℝ 2 H :=
    ((Cover.patchSplit D.C.m).symm.contDiff.comp hl).prodMk contDiff_snd
  have hu : IsOpen U := ((ho.prod isOpen_Ioo).preimage hH.continuous).inter
    (isOpen_lt continuous_const continuous_fst)
  have hid (z) (hz : z ∈ U) :
      (z.1, P z) ∈ X ∧ t (z.1, P z) = z.2 ∧ f (z.1, P z) = G z :=
    Regular.identities D i ho hc hm hi hz.2 hz.1.1 hz.1.2 (hr z.1 hz.1.1)
  obtain ⟨hx, ht, hf⟩ := row_regular D S ν h ξ w
  let J := fun v ↦ (v, P (v, s))
  have hj : Function.Injective J := fun _ _ e ↦ congrArg Prod.fst e
  rw [← hj.encard_image]
  refine (encard_mono ?_).trans (hN h hh ξ hξ w s a ha X (fun _ q ↦ ⟨q.1, mem_univ _⟩)
    hx t f ht hf rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  rintro _ ⟨v, ⟨hv, ha', hn⟩, rfl⟩
  have hv' : (v, s) ∈ U :=
    ⟨⟨hy v hv, hs⟩, (by norm_num : (0 : ℝ) < 3 / 5).trans_le hv.1⟩
  obtain ⟨hm', he, hg⟩ := hid _ hv'
  refine ⟨hm', he, (congrArg abs hg).trans ha', ?_⟩
  have hP : DifferentiableAt ℝ P (v, s) := by
    apply DifferentiableAt.comp (f := H) (g := F) (x := (v, s))
    · exact (hc.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds hv'.1)).differentiableAt (by norm_num)
    · exact (hH.differentiable (by norm_num)) _
  exact Regular.nonsingular (g := G) (t := t) (f := f) hP
    ((ht.contDiffAt (hx.mem_nhds hm')).differentiableAt (by norm_num))
    ((hf.contDiffAt (hx.mem_nhds hm')).differentiableAt (by norm_num))
    (eventually_of_mem (hu.mem_nhds hv') fun z hz ↦ (hid z hz).2) hn

#print axioms regular_count

end DefinableGradient.Polar.Exclusion
