module

public import DefinableGradient.ReturnDiskLifted

/-! # All three uniform estimates for the central lemma -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

/-- Lemma 6.5 (lem:return-work, eq:return-lifted).
The three uniform requirements in Lemma 6.4. In the last one take
the C¹ test to be the fixed-height slice of the given function. -/
theorem central_rows {n : ℕ+} {j : Point C.m → Point n}
    (hs : E ⊆ C.W)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ V ∈ C.family, V ⊆ E ∧
      ∀ y ∈ V, ∀ c, ‖fderiv ℝ ψ y c‖ ≤ ε * ‖fderiv ℝ j y c‖)
    (hrows : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ V ∈ C.family, ∀ y ∈ V,
    ∀ R ∈ 𝓘, LinearMap.det (fderiv ℝ C.ζ (y, R)).toLinearMap ≠ 0 ∧
    (C.ζ (y, R) ∈ B₀ → ∀ v : Point C.m × ℝ,
      C.a y * R * ‖toEuclideanLin (L (C.ζ (y, R))) (Cap.pair (fderiv ℝ C.ζ (y, R) v))‖ ≤
        κ * (C.a y)^2 * ((1 + ε) * |v.2| + K * ‖fderiv ℝ ψ y v.1‖)) ∧
    ∀ (c : Point C.m) (t : ℝ), ∀ f : Point C.m × ℝ → ℝ, ContDiffOn ℝ 1 f O → C.ζ (y, R) ∈ O →
      let d := fderiv ℝ C.ζ (y, R) (c, t)
      let w := C.ζ (y, R)
      (toEuclideanLin (C.g (b₀ (y, R))) d.1, d.2) =
        (-gradient (fun u ↦ f (u, w.2)) w.1, -deriv (fun r ↦ f (w.1, r)) w.2) →
      ‖c + toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ f (C.ζ (u, R))) y)‖ ≤
        C.a y * (K * ‖fderiv ℝ ψ y c‖ + ε * |t|) ∧
      |(C.a y)^2 * t + deriv (fun r ↦ f (C.ζ (y, r))) R| ≤
        (C.a y)^2 * (K * ‖fderiv ℝ ψ y c‖ + ε * |t|))
    {ρ : ℝ} {F : (Point C.m × ℝ) × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ρ)) :
    let T := Ioo 0 ρ
    let W := liftedField C.g F
    let H := fun z : (Point C.m × ℝ) × ℝ ↦ F (C.ζ z.1, z.2)
    let B' := (E ×ˢ Icc (1 / 2 : ℝ) 1) ∩ C.ζ ⁻¹' B₀
  (∀ ε ∈ Ioo (0 : ℝ) 1,
    (∃ V ∈ C.family, ∀ y ∈ E ∩ V, ∀ c, ‖fderiv ℝ ψ y c‖ ≤ ε * ‖fderiv ℝ j y c‖) ∧
    (∃ V ∈ C.family, ∀ y R, (y, R) ∈ B' ∩ (V ×ˢ C.I) → ∀ c t,
      LinearMap.det (fderiv ℝ C.ζ (y, R)).toLinearMap ≠ 0 ∧
      C.a y * R * ‖toEuclideanLin (L (C.ζ (y, R))) (Cap.pair (fderiv ℝ C.ζ (y, R) (c, t)))‖ ≤
        κ * (C.a y)^2 * ((1+ε) * |t| + K * ‖fderiv ℝ ψ y c‖)) ∧
    (∃ V ∈ C.family, ∀ y R, (y, R) ∈ B' ∩ (V ×ˢ C.I) → ∀ s ∈ T, ∀ c t,
      Cap.pair (fderiv ℝ C.ζ (y, R) (c, t)) = -W (C.ζ (y, R)) s →
      max ((C.a y)⁻¹ * ‖c + toEuclideanLin (C.G y)⁻¹
        (gradient (fun u ↦ H ((u, R), s)) y)‖)
        (((C.a y)^2)⁻¹ * |(C.a y)^2 * t + deriv (fun r ↦ H ((y, r), s)) R|) ≤
          K * ‖fderiv ℝ ψ y c‖ + ε * |t|)) := by
  intro T W H B' ε hε
  obtain ⟨V, hV, _, hv⟩ := hsmall ε hε.1
  obtain ⟨A, hA, ha⟩ := hrows ε hε
  refine ⟨⟨V, hV, fun y hy ↦ hv y hy.2⟩, ⟨A, hA, ?_⟩, A, hA, ?_⟩
  · intro y R h c t
    have h' := ha y h.2.1 R h.1.1.2
    exact ⟨h'.1, h'.2.1 h.1.2 (c, t)⟩
  intro y R h s hs' c t hgrad
  have hz : C.ζ (y, R) ∈ O := h.1.2.1
  have hf : ContDiffOn ℝ 1 (fun z ↦ F (z, s)) O :=
    (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, hs'⟩)
  have hu := unlift C (hO hz).1 hgrad
  have he : (C.ζ (y, R)).1 = b₀ (y, R) :=
    congrArg Prod.fst (C.radial.2 y (hs h.1.1.1) R h.2.2)
  have hgu : C.g (C.ζ (y, R)).1 = C.g (b₀ (y, R)) := congrArg C.g he
  rw [hgu] at hu
  obtain ⟨h₁, h₂⟩ := (ha y h.2.1 R h.1.1.2).2.2 c t _ hf hz hu
  have hy := C.width.2.1 _ (C.baseW.1.1 (hs h.1.1.1))
  exact max_le ((inv_mul_le_iff₀ hy).mpr h₁) ((inv_mul_le_iff₀ (sq_pos_of_pos hy)).mpr h₂)

#print axioms central_rows

end DefinableGradient.Return.DiskWork
