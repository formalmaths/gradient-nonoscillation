module

public import DefinableGradient.CapLabelGlobal

/-! # The unique energy at a given label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.EnergyBands
variable {m : ℕ} {V : Set (Point m)} {b : ℝ}
    {a c L : Point m → ℝ} {B : Set (Point m × ℝ)}
    {g e : Point m × ℝ → ℝ}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-inverse). Invert u on each
open energy interval at s v / b. Keep uniqueness within that interval. -/
theorem root (hb : 0 < b)
    (hB : B = {z | z.1 ∈ V ∧ z.2 ∈ Ioo (a z.1) (c z.1)})
    (hg : ∀ y ∈ V, 0 < L y ∧ StrictMonoOn (fun E ↦ g (y, E)) (Ioo (a y) (c y)) ∧
      BijOn (fun E ↦ g (y, E)) (Ioo (a y) (c y)) (Ioo 0 (L y))) :
    let H := V ×ˢ Ioo 0 b
    ∃ e : Point m × ℝ → ℝ, (∀ z ∈ H, (z.1, e z) ∈ B) ∧
      (∀ z ∈ H, ∀ E, (z.1, E) ∈ B → (g (z.1, E) = z.2 * (L z.1 / b) ↔ E = e z)) ∧
      ∀ y ∈ V, StrictMonoOn (fun s ↦ e (y, s)) (Ioo 0 b) ∧
        BijOn (fun s ↦ e (y, s)) (Ioo 0 b) (Ioo (a y) (c y)) := by
  intro H
  have hh (y) (hy : y ∈ V) : 0 < L y / b := div_pos (hg y hy).1 hb
  have hm (y) (_hy : y ∈ V) : b * (L y / b) = L y := by field_simp
  have h (z) (hz : z ∈ H) : ∃ E ∈ Ioo (a z.1) (c z.1),
      g (z.1, E) = z.2 * (L z.1 / b) := by
    have hp := hh _ hz.1
    exact (hg _ hz.1).2.2.2.2 ⟨mul_pos hz.2.1 hp,
      (mul_lt_mul_of_pos_right hz.2.2 hp).trans_eq (hm _ hz.1)⟩
  choose! e he hv using h
  have hin (z) (hz : z ∈ H) : (z.1, e z) ∈ B := by
    rw [hB]; exact ⟨hz.1,he z hz⟩
  have hu (z) (hz : z ∈ H) (E) (hE : (z.1, E) ∈ B) :
      g (z.1, E) = z.2 * (L z.1 / b) ↔ E = e z := by
    rw [hB] at hE
    rw [← hv z hz]
    exact ⟨fun h ↦ (hg _ hz.1).2.2.2.1 hE.2 (he z hz) h,fun h ↦ h ▸ rfl⟩
  refine ⟨e,hin,hu,fun y hy ↦ ?_⟩
  have hp := hh y hy
  have hd : MapsTo (fun s ↦ e (y, s)) (Ioo 0 b) (Ioo (a y) (c y)) :=
    fun s hs ↦ he (y, s) ⟨hy,hs⟩
  have hmono : StrictMonoOn (fun s ↦ e (y, s)) (Ioo 0 b) := by
    intro s hs t ht hst
    apply ((hg y hy).2.1.lt_iff_lt (hd hs) (hd ht)).mp
    exact (hv (y, s) ⟨hy,hs⟩).trans_lt
      ((mul_lt_mul_of_pos_right hst hp).trans_eq (hv (y, t) ⟨hy,ht⟩).symm)
  refine ⟨hmono,hd,hmono.injOn,?_⟩
  intro E hE
  have hi := (hg y hy).2.2.1 hE
  have hs : g (y, E) / (L y / b) ∈ Ioo 0 b :=
    ⟨div_pos hi.1 hp,(div_lt_iff₀ hp).mpr (hi.2.trans_eq (hm y hy).symm)⟩
  exact ⟨_,hs,((hu (y, _) ⟨hy,hs⟩ E (by rw [hB]; exact ⟨hy,hE⟩)).mp
    (div_mul_cancel₀ _ hp.ne').symm).symm⟩

#print axioms root

end DefinableGradient.Bands.Atlas
