module

public import DefinableGradient.ReturnDiskDensityBand
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), positivity and the finitely many exceptional labels -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

open Levels
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work), eq:return-h and eq:return-speed.
On the selected image the reciprocal density is positive and
cancels exactly the Jacobian in the label. -/
theorem density_cancel {d a f μ : ℝ} (hp : 0 < d) (hf : 0 < f) (he : d = a * f * μ) :
    0 < (a * μ)⁻¹ ∧ |d| * (a * μ)⁻¹ = f := by
  have hd : d = f * (a * μ) := by rw [he]; ring
  have ha := pos_of_mul_pos_right (hd ▸ hp : 0 < f * (a * μ)) hf.le
  rw [abs_of_pos hp,hd,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  exact ⟨inv_pos.mpr ha,rfl⟩

#print axioms density_cancel

/-- Lemma 6.5 (lem:return-work), the exceptional energies consist of
the finitely many omitted levels and images of finitely many removed
labels in each of the finitely many bands. -/
theorem density_missing {r s : ℕ} {e : Fin r → ℝ → ℝ} {h : ℝ → ℝ}
    {L : Set ℝ} {D : Fin r → Set ℝ}
    (hr : (L \ ⋃ i, e i '' T₀).encard ≤ s)
    (hf : ∀ i, {t ∈ T₀ | t ∉ D i}.Finite)
    (hp : ∀ i, ∀ t ∈ D i, 0 < h (e i t)) :
    {E ∈ L | h E = 0}.Finite := by
  have h₁ := finite_of_encard_le_coe hr
  have h₂ : (⋃ i, e i '' {t ∈ T₀ | t ∉ D i}).Finite :=
    finite_iUnion fun i ↦ (hf i).image _
  apply (h₁.union h₂).subset
  rintro E ⟨hl,he⟩
  by_cases hmem : E ∈ ⋃ i, e i '' T₀
  · obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hmem
    exact Or.inr (mem_iUnion.mpr ⟨i,t,⟨ht,fun h ↦ (hp i t h).ne' he⟩,rfl⟩)
  · exact Or.inl ⟨hl,hmem⟩

#print axioms density_missing

/-- Lemma 6.5 (lem:return-work), deleting only finitely many label
values leaves the Jacobian identity valid almost everywhere on (0,1). -/
theorem density_ae {e g h : ℝ → ℝ} {D : Set ℝ}
    (hf : {t ∈ T₀ | t ∉ D}.Finite)
    (hp : ∀ t ∈ D, |deriv e t| * h (e t) = g t) :
    ∀ᵐ t ∂volume.restrict T₀, |deriv e t| * h (e t) = g t := by
  have ha : ∀ᵐ t ∂volume, t ∉ {t ∈ T₀ | t ∉ D} :=
    compl_mem_ae_iff.mpr (hf.countable.measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with t ht h
  exact hp t (by by_contra hn; exact h ⟨ht,hn⟩)

#print axioms density_ae

end DefinableGradient.Return.DiskWork

