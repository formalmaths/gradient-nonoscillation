module

public import DefinableGradient.EnergyBandsImplicit

/-! # Increasing energy coordinates on the entire open interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable {m : ℕ} {V : Set (Point m)} {a c L : Point m → ℝ}
  {B : Set (Point m × ℝ)} {g e : Point m × ℝ → ℝ}

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). Solve g(y,E)=vℓ(y)
on each band, choosing the unique root on the open interval. -/
theorem coordinate (hb : B = {z | z.1 ∈ V ∧ z.2 ∈ Ioo (a z.1) (c z.1)})
    (hp : ∀ y ∈ V, 0 < L y)
    (hg : ∀ y ∈ V, BijOn (fun t ↦ g (y, t)) (Ioo (a y) (c y)) (Ioo 0 (L y))) :
    let D := V ×ˢ Ioo (0 : ℝ) 1
    ∃ e : Point m × ℝ → ℝ, (∀ z ∈ D, (z.1, e z) ∈ B) ∧
      ∀ z ∈ D, ∀ E, (z.1, E) ∈ B → (g (z.1, E) = z.2 * L z.1 ↔ E = e z) := by
  classical
  let D := V ×ˢ Ioo (0 : ℝ) 1
  have hex (z : Point m × ℝ) (hz : z ∈ D) :
      ∃ E ∈ Ioo (a z.1) (c z.1), g (z.1,E) = z.2 * L z.1 := by
    have hl := hp _ hz.1
    exact (hg _ hz.1).2.2 ⟨mul_pos hz.2.1 hl,mul_lt_of_lt_one_left hl hz.2.2⟩
  choose! e hm he using hex
  refine ⟨e,fun z hz ↦ by rw [hb]; exact ⟨hz.1,hm z hz⟩,?_⟩
  intro z hz E hE
  rw [hb] at hE
  rw [← he z hz]
  exact ⟨fun h ↦ (hg _ hz.1).2.1 hE.2 (hm z hz) h,fun h ↦ h ▸ rfl⟩

/-- Lemma 3.25 (lem:bands, it:band-inverse). The solution is a
strictly increasing bijection onto the whole original interval. -/
theorem coordinate_order (hb : B = {z | z.1 ∈ V ∧ z.2 ∈ Ioo (a z.1) (c z.1)})
    (hp : ∀ y ∈ V, 0 < L y)
    (hg : ∀ y ∈ V, StrictMonoOn (fun t ↦ g (y, t)) (Ioo (a y) (c y)) ∧
      BijOn (fun t ↦ g (y, t)) (Ioo (a y) (c y)) (Ioo 0 (L y)))
    (hm : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ B)
    (he : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, ∀ E, (z.1, E) ∈ B → (g (z.1, E) = z.2 * L z.1 ↔ E = e z))
    (y) (hy : y ∈ V) :
    StrictMonoOn (fun v ↦ e (y, v)) (Ioo 0 1) ∧
      BijOn (fun v ↦ e (y, v)) (Ioo 0 1) (Ioo (a y) (c y)) := by
  have hL := hp y hy
  have hmap : MapsTo (fun v ↦ e (y,v)) (Ioo 0 1) (Ioo (a y) (c y)) := by
    intro v hv
    have h := hm (y,v) ⟨hy,hv⟩
    rw [hb] at h
    exact h.2
  have heq (v) (hv : v ∈ Ioo (0 : ℝ) 1) : g (y,e (y,v)) = v * L y :=
    (he (y,v) ⟨hy,hv⟩ _ (hm _ ⟨hy,hv⟩)).mpr rfl
  have hmono : StrictMonoOn (fun v ↦ e (y,v)) (Ioo 0 1) := by
    intro v hv w hw hvw
    exact ((hg y hy).1.lt_iff_lt (hmap hv) (hmap hw)).mp
      (by simpa only [heq v hv,heq w hw] using mul_lt_mul_of_pos_right hvw hL)
  refine ⟨hmono,hmap,hmono.injOn,?_⟩
  intro E hE
  have h := (hg y hy).2.1 hE
  have hv : g (y,E) / L y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos h.1 hL,(div_lt_one hL).mpr h.2⟩
  exact ⟨_,hv,((he (y,_) ⟨hy,hv⟩ E (by rw [hb]; exact ⟨hy,hE⟩)).mp
    (div_mul_cancel₀ _ hL.ne').symm).symm⟩

#print axioms coordinate
#print axioms coordinate_order

end DefinableGradient.Levels.EnergyBands
