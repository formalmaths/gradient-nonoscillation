module

public import DefinableGradient.ReturnDiskApplyRows
public import DefinableGradient.ReturnDiskSelector

/-! # The central estimate on a smooth label -/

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

set_option maxHeartbeats 700000 in
-- The pulled function and the two gradients involve three nested product spaces.
/-- Lemma 6.5 (lem:return-work, eq:return-lifted).
Apply 6.4 to a single smooth label. The derivative of the composite
in the radial coordinate is the physical directional derivative. -/
theorem one_band {n : ℕ+} {j : Point C.m → Point n}
    (hE : E ∈ C.family) (hs : E ⊆ C.W)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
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
    (hunit : C.K = 1) (he : IsOpen E) (hdO : DefProduct C.S O)
    (hψ : ContDiffOn ℝ 2 ψ E) (hbψ : Bornology.IsBounded (ψ '' E)) (hdψ : C.S.DefMap E ψ)
    (hj : ContDiffOn ℝ 2 j E) (hbj : Bornology.IsBounded (j '' E)) (hdj : C.S.DefMap E j)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hk : 1 ≤ κ) (hK : 1 ≤ K)
    {ρ : ℝ} {F : (Point C.m × ℝ) × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ρ)) (hρ : 0 < ρ)
    (hdF : DefHeight C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F))
    (hpos : ∀ Y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun r ↦ F (Y, r)) s)
    {D : Set (Point C.m × ℝ)}
    (hsub : D ⊆ E ×ˢ Ioo 0 1) (hD : IsOpen D) (hdD : DefProduct C.S D)
    {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
    (he' : ContDiffOn ℝ 2 e (E ×ˢ Ioo 0 1))
    (hde : Cap.DefGraph C.S (E ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hσ : ContDiffOn ℝ 2 σ (E ×ˢ Ioo 0 1)) (hdσ : Cap.DefGraph C.S (E ×ˢ Ioo 0 1) σ)
    (hbσ : Bornology.IsBounded (σ '' (E ×ˢ Ioo 0 1)))
    {q : Point C.m × ℝ → Point C.m} {A : Point C.m × ℝ → Point C.k}
    {μ : Point C.m × ℝ → ℝ} (hdq : Cap.DefGraph C.S D q) (hdA : Cap.DefGraph C.S D A)
    (hdμ : Cap.DefGraph C.S D (singletonCoord ∘ μ))
    (hlabel : ∀ y v, (y, v) ∈ D → 0 < μ (y, v) ∧
    μ (y, v)^2 = ‖A (y, v)‖^2 +
      (C.a y)^2 * ‖fderiv ℝ j y (Matrix.toEuclideanLin (C.G y)⁻¹ (q (y, v)))‖^2 ∧
    gradient (fun u ↦ e (u, v)) y = q (y, v) + C.a y •
      Matrix.toEuclideanLin (jacobian (fun u ↦ σ (u, v)) y).transpose (A (y, v)) ∧
    ‖deriv (fun r ↦ σ (y, r)) v‖ ≤ 2 * (C.k.val : ℝ) ∧
    0 < deriv (fun r ↦ e (y, r)) v ∧
    deriv (fun r ↦ e (y, r)) v ≤ (1 + 2 * (C.k.val : ℝ)) * C.a y * μ (y, v)) :
    ∃ J ∈ C.family, J ⊆ E ∧ ∀ y ∈ J, ∀ R ∈ 𝓘, ∀ Y ∈ B₀, ∀ s ∈ Ioo 0 ρ,
        Y = C.ζ (y, R) → ∀ v, (y, v) ∈ D → F (Y, s) = e (y, v) →
        1 ≤ γ * (C.a y * μ (y, v))⁻¹ * deriv (fun r ↦ F (Y, r)) s →
        |fderiv ℝ (fun w ↦ F (w, s)) Y (deriv (fun r ↦ C.ζ (y, r)) R)| ≤
          γ * deriv (fun r ↦ F (Y, r)) s →
        Y.2 * ‖toEuclideanLin (L Y) (liftedField C.g F Y s)‖ ≤
          3 * κ * γ * deriv (fun r ↦ F (Y, r)) s := by
  let H := fun z : (Point C.m × ℝ) × ℝ ↦ F (C.ζ z.1, z.2)
  obtain ⟨J, hJ, hJE, h⟩ := central_original C.toAnchored hunit E hE he hs p n ψ j
    hψ hbψ hdψ hj hbj hdj D hsub hD hdD e σ he' hde hσ hdσ hbσ q A μ hdq hdA hdμ hlabel
    γ hγ ρ κ K hρ (zero_lt_one.trans_le hk) hK O hO ho hdO B₀ (fun _ hx ↦ hx.1) L F
    hF hdF hpos H (fun _ _ _ _ ↦ rfl) (central_rows C hs hO hsmall hrows hF)
  refine ⟨J, hJ, hJE, ?_⟩
  rintro y hy R hr _ hz s ht rfl v hdv hval hmass hrad
  have hy' := hs (hJE hy)
  have hi := radius_mem C.toAnchored hr
  have hi' : IsOpen C.I := by rw [C.interval]; exact isOpen_Ioo
  have ha := C.width.2.1 _ (C.baseW.1.1 hy')
  have hm := mul_pos ha (hlabel y v hdv).1
  have hz₂ : (C.ζ (y, R)).2 = C.a y * R := congrArg Prod.snd (C.radial.2 _ hy' _ hi)
  rw [hz₂]
  refine h y R ⟨⟨hJE hy, hr⟩, hz⟩ v (hsub hdv).2 s ht hy hdv hval (max_le ?_ ?_)
  · rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hm, one_mul] at hmass
    exact hmass
  · have hf : ContDiffOn ℝ 1 (fun z ↦ F (z, s)) O :=
      (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, ht⟩)
    have hf' := (hf.contDiffAt (ho.mem_nhds hz.1)).differentiableAt one_ne_zero
    have hz' : ContDiffOn ℝ 2 (fun r ↦ C.ζ (y, r)) C.I :=
      (Central.radial_regular C.toAnchored Subset.rfl).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hy', h⟩)
    have hd := (hz'.contDiffAt (hi'.mem_nhds hi)).differentiableAt (by norm_num)
    have hd' := (hf'.hasFDerivAt.comp_hasDerivAt R hd.hasDerivAt).deriv
    exact (congrArg abs hd').le.trans hrad

#print axioms one_band

end DefinableGradient.Return.DiskWork
