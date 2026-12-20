module

public import DefinableGradient.ReturnExclusionRootBadGraph
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), joint derivative tests for the excluded radii -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝔸₀" => Ioo (1 / 2 : ℝ) 1
variable {ℓ j : ℕ} {n N : ℕ+} {O : Set (Point ℓ)} {Z : Set (Point ℓ × ℝ)}
    {F : Fin j → Point ℓ × ℝ → ℝ} {S : Point ℓ × ℝ → ℝ} {ζ : ℝ → Point ℓ}
    {ρ γ α β : ℝ} {R E s : ℝ}

variable {𝓢 : OMinimal} {m d : ℕ} {W : Set (Point m)} {I : Point m → Set (ℝ × ℝ)}
    {f : Point m → ℝ × ℝ → ℝ} {x : Point d → Point m} {r e t a b : Point d → ℝ}

/-- Proposition 6.8 (prop:return), eq:return-bad-radius. Encode the
base point together with R and E and extend the label by zero. The
extension is used only to evaluate derivatives at interior points
of each open fiber. -/
theorem section_extension
    (hg : ∀ {n : ℕ} {p : Point n → Point m} {u v w : Point n → ℝ}, 0 < n →
      Tuple p → Term u → Term v → Term w →
      Test 𝓢 (fun z ↦ p z ∈ W ∧ (u z, v z) ∈ I (p z) ∧ w z = f (p z) (u z, v z))) :
    ∃ h : Point (m + 2) → ℝ, 𝓢.DefScalar univ h ∧ ∀ y ∈ W, ∀ z ∈ I y,
      h (concatenate y (coords z)) = f y z := by
  let x := fstCoord m 2
  let z := fun v ↦ (last m 2 v 0,last m 2 v 1)
  let A := {v | x v ∈ W ∧ z v ∈ I (x v)}
  let g := fun v ↦ f (x v) (z v)
  have h : Test 𝓢 (fun v : Point (m+2+1) ↦ fstCoord (m + 2) 1 v ∈ A ∧
      last (m + 2) 1 v 0 = g (fstCoord (m + 2) 1 v)) := by
    apply iff_test (hg (Nat.succ_pos _) ((first m 2).lift 1) ((second m 2 0).lift 1)
      ((second m 2 1).lift 1) (second (m + 2) 1 0))
    exact fun _ ↦ and_assoc.symm
  have ha : 𝓢.DefSet A := by
    apply iff_test (exists_real (Nat.succ_pos _) (P := fun v t ↦ v ∈ A ∧ t = g v) h)
    exact fun _ ↦ ⟨fun h ↦ h.choose_spec.1,fun h ↦ ⟨_,h,rfl⟩⟩
  refine ⟨_,Smooth.extension (Nat.succ_pos _) ha (scalar_of_test h),?_⟩
  intro y hy w hw
  have he : x (concatenate y (coords w)) = y := fstCoord_concat _ _
  have hz : z (concatenate y (coords w)) = w := by unfold z; rw [last_concat]; rfl
  have hmem : concatenate y (coords w) ∈ A := by
    change x _ ∈ W ∧ z _ ∈ I (x _)
    rw [he,hz]
    exact ⟨hy,hw⟩
  rw [indicator_of_mem hmem]
  unfold g
  rw [he,hz]

#print axioms section_extension

/-- Proposition 6.8 (prop:return), eq:return-bad-radius. The two
directions in the last coordinate block keep the base fixed. The
joint derivative values on the open fiber are the partials of Υ. -/
theorem section_partials {h : Point (m + 2) → ℝ}
    (he : ∀ y ∈ W, ∀ z ∈ I y, h (concatenate y (coords z)) = f y z)
    (ho : ∀ y ∈ W, IsOpen (I y)) {y : Point m} (hy : y ∈ W) {z : ℝ × ℝ} (hz : z ∈ I y) :
    let p := concatenate y (coords z)
    deriv (fun t : ℝ ↦ h (p + t • concatenate (0 : Point m) (coords (0,1)))) 0 =
        energy (f y) z.1 z.2 ∧
    deriv (fun t : ℝ ↦ h (p + t • concatenate (0 : Point m) (coords (1,0)))) 0 =
        radial (f y) z.1 z.2 := by
  intro p
  have hshift (w : ℝ × ℝ) :
      (fun t : ℝ ↦ h (p + t • concatenate (0 : Point m) (coords w))) =ᶠ[𝓝 0]
        fun t ↦ f y (z + t • w) := by
    have ht : Tendsto (fun t : ℝ ↦ z + t • w) (𝓝 0) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ ↦ z + t • w) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    filter_upwards [ht.eventually ((ho y hy).eventually_mem hz)] with t hu
    have hadd : coords z + t • coords w = coords (z + t • w) := by
      ext i
      fin_cases i <;> rfl
    unfold p
    rw [Smooth.translate,hadd,he _ hy _ hu]
  rw [(hshift (0,1)).deriv_eq,(hshift (1,0)).deriv_eq]
  have hE (t : ℝ) : z + t • ((0,1) : ℝ × ℝ) = (z.1,z.2+t) := by ext <;> simp
  have hR (t : ℝ) : z + t • ((1,0) : ℝ × ℝ) = (z.1+t,z.2) := by ext <;> simp
  simp only [hE,hR]
  exact ⟨by simpa [energy,radial] using deriv_comp_const_add (fun t ↦ f y (z.1,t)) z.2 0,
    by simpa [energy,radial] using deriv_comp_const_add (fun t ↦ f y (t,z.2)) z.1 0⟩

#print axioms section_partials

end DefinableGradient.Polar.Exclusion
