module

public import DefinableGradient.ReturnExclusionWorkBound
public import DefinableGradient.ReturnExclusionRootAttained

/-! # The common disk work, time control, grid and row bounds -/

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

/-- Proposition 6.8 (prop:return, eq:return-work through
eq:return-work-rows). Apply Lemma 6.5 once to the unit disk, with
the original work and grid. Intersect the resulting row domains
over all the bands, retaining W₄ even for an empty family. -/
theorem work {ι : Type} [Finite ι] {F : ι → Point μ × ℝ → ℝ}
    (hk : D.K = 1) (hp : previous D.toWidth)
    (hκ : 1 ≤ κ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) (hb : 3 * κ * γ < b)
    (hW : W ∈ D.family) (hw : IsOpen W)
    (hc : ContDiffOn ℝ 1 Z W) (hz : Bornology.IsBounded (Z '' W)) (hd : D.S.DefMap W Z)
    (hO : O ⊆ Lift.cylinder W (Ioi 0)) (ho : IsOpen O) (hdO : D.S.DefSet O)
    (hL : ContDiffOn ℝ 1 L O) (hdL : D.S.DefMatrix O L)
    (hpay : ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ v : Point μ,
      ‖toEuclideanLin (L y) v‖ ≤ κ * Lift.last y *
        (‖fderiv ℝ Z (Lift.base y) (Lift.base v)‖ + |fderiv ℝ u₀ y v|))
    (hm : ∀ y ∈ O, a y = Lift.last y ∧
      (g y)⁻¹ = diskDiag (D.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hf : ∀ j, ContDiffOn ℝ 2 (F j) (O ×ˢ Ioo 0 ρ) ∧
      Cap.DefGraph D.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ F j) ∧
      ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F j (y, t)) s) :
    ∃ G ∈ D.family, IsOpen G ∧ ∃ Y ∈ D.family, Y ⊆ G ∧ G ⊆ D.W ∧
    ∃ U₂ ∈ D.𝓓, U₂ ∩ D.Ldisk ⊆ D.times ∩ D.y ⁻¹' G ∧
    ∃ (w k : Point D.m × ℝ → ℝ) (l : ℕ+) (α : Point l) (h : Point D.m → Point l),
      Bornology.IsBounded (w '' (G ×ˢ univ)) ∧ ContinuousOn w (G ×ˢ univ) ∧
      Cap.DefGraph D.S (G ×ˢ univ) (singletonCoord ∘ k) ∧
      (∀ x ∈ G, ∀ E : ℝ, 0 ≤ k (x, E)) ∧
      (∀ x ∈ G, Integrable (fun E ↦ k (x, E)) ∧
        {E ∈ diskRange D.toNormal D.θ x | k (x, E) = 0}.Finite) ∧
      (∀ x ∈ G, ∀ s t : ℝ, s < t →
        w (x,t) - w (x,s) = ∫ E in s..t, k (x,E)) ∧
      (∀ x ∈ G, ∀ s t : ℝ, s < t → 0 ≤ ∫ E in s..t, k (x,E)) ∧
      (∀ s ∈ U₂ ∩ D.Ldisk, ∀ t ∈ U₂ ∩ D.Ldisk, s ≤ t → Icc s t ⊆ U₂ ∩ D.Ldisk →
        w (D.y t,D.energyAt t) - w (D.y s,D.energyAt s) ≤ 1 / 512 -
          (16 : ℝ)⁻¹ * Metric.diam ((fun r ↦ ‖profile D.toWidth r‖) '' Icc s t)) ∧
      WorkGrid D.S G w l α h ∧
      ∀ x ∈ Y, ∀ r ∈ 𝔸, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ j, ∀ s ∈ Ioo 0 ρ,
        y = Cap.pair (D.ζ (x, r)) →
        1 ≤ γ * k (x,F j (y, s)) * deriv (fun t ↦ F j (y, t)) s →
        |fderiv ℝ (fun v ↦ F j (v, s)) y (deriv (fun t ↦ Cap.pair (D.ζ (x, t))) r)| ≤
          γ * deriv (fun t ↦ F j (y, t)) s →
        (∀ i, |workRow a g L (F j) i y s| ≤ 3 * κ * γ) ∧ 3 * κ * γ < b := by
  classical
  obtain ⟨hs,ho',hd',hl,hl'⟩ := work_matrix hO ho hdO hL hdL
  obtain ⟨G,hG,hgo,w,k,hwb,hwc,hkd,hn,hgw,hint,⟨l,α,h,hgrid⟩,⟨U₂,hU,hsub,htoll⟩,hrows⟩ :=
    return_work_original D hk hp q κ γ hκ hγ W hW hw Z hc hz hd _ hs ho' hd'
      _ hl hl' (work_pay D hW hO ho hpay)
  have hrow (j : ι) : ∃ J ∈ D.family,
      ∀ x ∈ J, ∀ r ∈ 𝔸, ∀ y ∈ O ∩ u₀ ⁻¹' 𝕍, ∀ s ∈ Ioo 0 ρ,
        y = Cap.pair (D.ζ (x, r)) →
        1 ≤ γ * k (x,F j (y, s)) * deriv (fun t ↦ F j (y, t)) s →
        |fderiv ℝ (fun v ↦ F j (v, s)) y (deriv (fun t ↦ Cap.pair (D.ζ (x, t))) r)| ≤
          γ * deriv (fun t ↦ F j (y, t)) s →
        ∀ i, |workRow a g L (F j) i y s| ≤ 3 * κ * γ := by
    obtain ⟨h₁,h₂,h₃⟩ := hf j
    obtain ⟨h₄,h₅,h₆⟩ := work_height h₁ h₂ h₃
    obtain ⟨J,hJ,hjg,happ⟩ := hrows ρ hρ _ h₄ h₅ h₆
    exact ⟨J,hJ,work_rows D hO ho hm h₁ h₃ (hjg.trans hgw) happ⟩
  choose J hj hr using hrow
  have hmem (T : Finset ι) : G ∩ ⋂ i ∈ T, J i ∈ D.family := by
    induction T using Finset.induction_on with
    | empty => simpa using hG
    | insert i T _ ih =>
      rw [Finset.set_biInter_insert,inter_left_comm]
      exact D.complete_family.inter_mem (hj i) ih
  let : Fintype ι := Fintype.ofFinite ι
  have hY : G ∩ ⋂ i, J i ∈ D.family := by simpa using hmem Finset.univ
  refine ⟨G,hG,hgo,_,hY,inter_subset_left,hgw,U₂,hU,hsub,w,k,l,α,h,hwb,hwc,hkd,hn,?_,
    fun x hx s t hst ↦ (hint x hx s t hst).2.2,?_,htoll,hgrid,?_⟩
  · intro x hx
    obtain ⟨hi,hf',_⟩ := hint x hx 0 1 one_pos
    rw [disk_range_eq D hk (hgw hx)]
    exact ⟨hi,hf'.subset fun _ h' ↦ ⟨⟨hx,h'.1⟩,h'.2⟩⟩
  · exact fun x hx _ _ hst ↦ intervalIntegral.integral_nonneg hst.le (fun v _ ↦ hn x hx v)
  · intro x hx r hR y hy j s hs he h₁ h₂
    exact ⟨hr j x (mem_iInter.mp hx.2 j) r hR y hy s hs he h₁ h₂,hb⟩

#print axioms work


end DefinableGradient.Polar.Exclusion
