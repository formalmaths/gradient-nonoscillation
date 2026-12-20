module

public import DefinableGradient.FootLocalInverse

/-! # Openness and C² inverse maps for θ and Λ -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Differentiate
the left inverse identity on T, then apply the inverse function theorem
to θ and to its composition with the normal chart. -/
theorem coordinate_inverse {A : Set (Point C.m)} (ha : IsOpen A)
    (hm : MapsTo (theta C ψ) (A ×ˢ C.D) C.T)
    (ht : ContDiffOn ℝ 2 (theta C ψ) (A ×ˢ C.D))
    (hl : ContDiffOn ℝ 2 (C.Φ ∘ theta C ψ) (A ×ˢ C.D))
    (hi : InjOn (theta C ψ) (A ×ˢ C.D))
    (hd : ∀ x ∈ A ×ˢ C.D, LinearMap.det (fderiv ℝ (theta C ψ) x).toLinearMap ≠ 0) :
    let T := theta C ψ
    let L := C.Φ ∘ T
    let B := A ×ˢ C.D
    InjOn L B ∧ (IsOpen (T '' B) ∧ IsOpen (L '' B)) ∧
    ∃ i j, LeftInvOn i T B ∧ LeftInvOn j L B ∧
      ContDiffOn ℝ 2 i (T '' B) ∧ ContDiffOn ℝ 2 j (L '' B) := by
  intro T L B
  have ho : IsOpen B := ha.prod (by rw [C.disk]; exact Metric.isOpen_ball)
  obtain ⟨hp,hq,hv,_,he,_⟩ := C.chart
  have hinj : InjOn L B := he.injOn.comp hi hm
  have hj (x) (hx : x ∈ B) : Function.Injective (fderiv ℝ T x) := by
    have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hd x hx))
    exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
  have hk (x) (hx : x ∈ B) : Function.Injective (fderiv ℝ L x) := by
    have hn := C.tube.2.1.mem_nhds (hm hx)
    have hf := (hp.contDiffAt hn).differentiableAt one_ne_zero
    have hg := (hq.contDiffAt (C.openV.mem_nhds (hv (hm hx)))).differentiableAt one_ne_zero
    have hid : C.invΦ ∘ C.Φ =ᶠ[𝓝 (T x)] id := Filter.eventuallyEq_of_mem hn he
    have h := (hg.hasFDerivAt.comp (T x) hf.hasFDerivAt).unique
      ((hasFDerivAt_id (T x)).congr_of_eventuallyEq hid)
    have h₁ : Function.Injective (fderiv ℝ C.Φ (T x)) :=
      Function.LeftInverse.injective (g := fderiv ℝ C.invΦ (C.Φ (T x)))
        (fun v ↦ DFunLike.congr_fun h v)
    have h₂ := (ht.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
    change Function.Injective (fderiv ℝ (C.Φ ∘ T) x)
    rw [(hf.hasFDerivAt.comp x h₂.hasFDerivAt).fderiv]
    exact h₁.comp (hj x hx)
  obtain ⟨h₁,i,hi₁,hci⟩ := inverse_on rfl ho hi ht hj
  obtain ⟨h₂,j,hj₁,hcj⟩ := inverse_on (by
    rw [Module.finrank_prod]
    change Module.finrank ℝ (Point C.m) + Module.finrank ℝ (Point C.k) =
      Module.finrank ℝ (Point (C.m + C.k.val))
    simp [Point]) ho hinj hl hk
  exact ⟨hinj,⟨h₁,h₂⟩,i,j,hi₁,hj₁,hci,hcj⟩

#print axioms coordinate_inverse

end DefinableGradient.NormalChart.Foot
