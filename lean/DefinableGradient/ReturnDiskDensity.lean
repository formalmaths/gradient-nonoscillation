module

public import DefinableGradient.ReturnDiskDensityValues
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), the work density on all energies -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

open Levels
local notation "T₀" => Ioo (0 : ℝ) 1

open Classical in
/-- Lemma 6.5 (lem:return-work). The density in
eq:return-h is nonnegative on the full domain. Over 𝒳 it is integrable,
misses only finitely many levels and recovers every work increment. -/
theorem density_integral (C : Comparison) {V X : Set (Point C.m)} {r s : ℕ} {M : ℝ}
    {e v f : Fin r → Point C.m × ℝ → ℝ} {D : Fin r → Set (Point C.m × ℝ)}
    {μ h w : Point C.m × ℝ → ℝ} (hs : X ⊆ V)
    (hc : ∀ i, ContDiffOn ℝ 2 (e i) (V ×ˢ T₀))
    (hv : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1))
    (hf : ∀ i, Density C.S V M (f i))
    (hi : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, (y, e i (y, t)) ∈ C.E ∧
      0 < deriv (fun x ↦ e i (y, x)) t ∧ v i (y, e i (y, t)) = t)
    (hm : ∀ i, ∀ y ∈ V, Monotone (fun E ↦ v i (y, E)))
    (hr : ∀ y ∈ V, ({E | (y, E) ∈ C.E} \ ⋃ i, (fun t ↦ e i (y, t)) '' T₀).encard ≤ s)
    (ho : ∀ y ∈ V, ∀ i j, i < j → ∀ t ∈ T₀, ∀ u ∈ T₀, e i (y, t) < e j (y, u))
    (hp : ∀ i, ∀ y ∈ V, ∀ t ∈ T₀, deriv (fun x ↦ e i (y, x)) t =
      C.a y * f i (y, t) * μ (y, e i (y, t)))
    (hw : ∀ y ∈ V, ∀ E, w (y, E) = ∑ i, primitive (f i) y (v i (y, E)))
    (hd : ∀ i, D i ⊆ V ×ˢ T₀)
    (hmss : ∀ i, ∀ y ∈ X, {t ∈ T₀ | (y, t) ∉ D i}.Finite)
    (hh : ∀ z ∈ V ×ˢ (univ : Set ℝ), h z = if z ∈ ⋃ i, (fun x ↦ (x.1, e i x)) '' D i
      then (C.a z.1 * μ z)⁻¹ else 0) :
    (∀ y ∈ V, ∀ E : ℝ, 0 ≤ h (y, E)) ∧
    ∀ y ∈ X, ∀ α τ : ℝ, α < τ → Integrable (fun E ↦ h (y, E)) ∧
      {E : ℝ | (y, E) ∈ C.E ∧ h (y, E) = 0}.Finite ∧
        w (y, τ) - w (y, α) = ∫ E in α..τ, h (y, E) := by
  let P := ⋃ i, (fun x ↦ (x.1,e i x)) '' D i
  have hval (i) (y) (t) (ht : (y,t) ∈ D i) :
      0 < h (y,e i (y,t)) ∧ |deriv (fun x ↦ e i (y,x)) t| * h (y,e i (y,t)) = f i (y,t) := by
    obtain ⟨hy,hu⟩ := hd i ht
    have hmem : (y,e i (y,t)) ∈ P := mem_iUnion.mpr ⟨i,(y,t),ht,rfl⟩
    rw [hh (y,e i (y,t)) ⟨hy,mem_univ _⟩,ite_eq_left hmem]
    exact density_cancel (hi i y hy t hu).2.1 ((hf i).2.1 (hd i ht)).1 (hp i y hy t hu)
  have hfill (y) (hy : y ∈ V) (E : ℝ) : h (y,E) ≠ 0 → (y,E) ∈ P := by
    intro hn
    by_contra hx
    exact hn ((hh _ ⟨hy,mem_univ _⟩).trans (ite_eq_right hx))
  constructor
  · intro y hy E
    by_cases hz : h (y,E) = 0
    · exact hz.ge
    obtain ⟨i,⟨x,t⟩,ht,he⟩ := mem_iUnion.mp (hfill y hy E hz)
    rw [← he]
    exact (hval i x t ht).1.le
  intro y hy α τ _
  have hy' := hs hy
  let A := fun i ↦ {t : ℝ | (y,t) ∈ D i}
  have hzero (E : ℝ) (hne : E ∉ ⋃ i, (fun t ↦ e i (y,t)) '' T₀) : h (y,E) = 0 := by
    by_contra hn
    obtain ⟨i,⟨x,t⟩,ht,he⟩ := mem_iUnion.mp (hfill y hy' E hn)
    obtain ⟨hxy,hE⟩ := Prod.mk.inj he
    change x = y at hxy
    subst x
    exact hne (mem_iUnion.mpr ⟨i,t,(hd i ht).2,hE⟩)
  have hband (i) : ContDiffOn ℝ 2 (fun t ↦ e i (y,t)) T₀ :=
    (hc i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ⟨hy',ht⟩)
  obtain ⟨hint,hcut⟩ := stack_integral (v := fun i E ↦ v i (y,E))
    (g := fun i t ↦ f i (y,t)) (h := fun E ↦ h (y,E)) hband
    (fun i E ↦ hv i (show (y,E) ∈ V ×ˢ (univ : Set ℝ) from ⟨hy',mem_univ _⟩))
    (fun i ↦ hm i y hy') (fun i t ht ↦ (hi i y hy' t ht).2.2)
    (fun i ↦ WorkPrimitive.integrable (hf i) hy')
    (fun i ↦ density_ae (e := fun t ↦ e i (y,t)) (g := fun t ↦ f i (y,t))
      (h := fun E ↦ h (y,E)) (D := A i) (hmss i y hy) (fun t ht ↦ (hval i y t ht).2))
    (ho y hy') hzero
  refine ⟨hint,density_missing (D := A) (h := fun E ↦ h (y,E)) (hr y hy')
    (fun i ↦ hmss i y hy) (fun i t ht ↦ (hval i y t ht).1),?_⟩
  have hw' (E) : w (y,E) = ∫ x in Iio E, h (y,x) := (hw y hy' E).trans (hcut E).symm
  rw [hw',hw']
  exact intervalIntegral.integral_Iio_sub_Iio' hint.integrableOn hint.integrableOn

#print axioms density_integral

end DefinableGradient.Return.DiskWork

