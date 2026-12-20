module

public import DefinableGradient.EnergyBandsRange
public import DefinableGradient.FootImplicit

/-! # Implicit regularity on the full parameter band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). A positive derivative
on the real line gives an invertible Fréchet differential. -/
theorem invertible_real {f : ℝ → ℝ} {E : ℝ} (h : 0 < deriv f E) :
    (fderiv ℝ f E).IsInvertible := by
  have hv (r : ℝ) : fderiv ℝ f E r = r * deriv f E := by
    rw [← smul_eq_mul,deriv,← map_smul,smul_eq_mul,mul_one]
  let L := (deriv f E)⁻¹ • (ContinuousLinearMap.id ℝ ℝ)
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := L)
  · apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ f E ((deriv f E)⁻¹ * t) = t
    rw [hv]
    field_simp
  · apply ContinuousLinearMap.ext
    intro t
    change (deriv f E)⁻¹ * fderiv ℝ f E t = t
    rw [hv]
    field_simp

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). Apply the implicit
function theorem to g(y,E)−vℓ(y). The open band contains the local
branch near the given root. Uniqueness there identifies it with e. -/
theorem implicit_height {m : ℕ} {B D : Set (Point m × ℝ)}
    {g : Point m × ℝ → ℝ} {L : Point m → ℝ} {e : Point m × ℝ → ℝ}
    (ho : IsOpen B) (hd : IsOpen D) (hg : ContDiffOn ℝ 2 g B)
    (hL : ContDiffOn ℝ 2 (fun z ↦ L z.1) D)
    (hm : ∀ z ∈ D, (z.1, e z) ∈ B)
    (he : ∀ z ∈ D, ∀ E, (z.1, E) ∈ B → (g (z.1, E) = z.2 * L z.1 ↔ E = e z))
    (hp : ∀ z ∈ D, 0 < deriv (fun t ↦ g (z.1, t)) (e z)) :
    ContDiffOn ℝ 2 e D := by
  let F := fun w : (Point m × ℝ) × ℝ ↦ g (w.1.1,w.2) - w.1.2 * L w.1.1
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  intro z hz
  have hc : ContDiffAt ℝ 2 F (z,e z) := by
    have hc := (hg.contDiffAt (ho.mem_nhds (hm z hz))).comp (z,e z)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hLc : ContDiffAt ℝ 2 ((fun w : Point m × ℝ ↦ L w.1) ∘ Prod.fst) (z,e z) :=
      (hL.contDiffAt (hd.mem_nhds hz)).comp (z,e z) contDiffAt_fst
    exact hc.sub (contDiffAt_fst.snd.mul hLc)
  have hj : HasFDerivAt (fun t ↦ (z,t)) (ContinuousLinearMap.inr ℝ (Point m × ℝ) ℝ) (e z) :=
    (hasFDerivAt_const z (e z)).prodMk (hasFDerivAt_id (e z))
  have hv : ((fderiv ℝ F (z,e z)).comp
      (ContinuousLinearMap.inr ℝ (Point m × ℝ) ℝ)).IsInvertible := by
    rw [← ((hc.differentiableAt h₂).hasFDerivAt.comp (e z) hj).fderiv]
    apply invertible_real
    change 0 < deriv (fun t ↦ g (z.1,t) - z.2 * L z.1) (e z)
    rw [deriv_sub_const]
    exact hp z hz
  let φ := hc.implicitFunction h₂ hv
  have hφ : ContDiffAt ℝ 2 φ z := hc.contDiffAt_implicitFunction h₂ hv
  have h₀ : φ z = e z := hc.implicitFunction_apply_self h₂ hv
  have heq : F (z,e z) = 0 := sub_eq_zero.mpr ((he z hz _ (hm z hz)).mpr rfl)
  have hh : ∀ᶠ w in 𝓝 z, F (w,φ w) = F (z,e z) :=
    hc.eventually_apply_implicitFunction h₂ hv
  have hB : ∀ᶠ w in 𝓝 z, (w.1,φ w) ∈ B :=
    (continuousAt_fst.prodMk hφ.continuousAt)
      (ho.mem_nhds (show (z.1,φ z) ∈ B by rw [h₀]; exact hm z hz))
  apply ContDiffAt.contDiffWithinAt
  apply hφ.congr_of_eventuallyEq
  filter_upwards [hd.mem_nhds hz,hh,hB] with w hw hf hb
  exact ((he w hw _ hb).mp (sub_eq_zero.mp (hf.trans heq))).symm

#print axioms invertible_real
#print axioms implicit_height

end DefinableGradient.Levels.EnergyBands
