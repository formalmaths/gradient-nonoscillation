module

public import DefinableGradient.ReturnDiskGridSamples

/-! # Truncated labels and the value below all bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

/-- Lemma 6.5 (lem:return-work, eq:return-truncate). Monotonicity
of the inverse label gives the strict sublevel interval. For a point
below the target, either a later point remains below it or the
intermediate value theorem attains the target at a later point. -/
theorem truncate {e v : ℝ → ℝ} (hc : ContinuousOn e (Ioo 0 1))
    (hr : ∀ E, v E ∈ Icc 0 1) (hm : Monotone v)
    (hi : ∀ t ∈ Ioo 0 1, v (e t) = t) (E : ℝ) :
    {t ∈ Ioo 0 1 | e t < E} = Ioo 0 (v E) := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht.1,?_⟩
    obtain ⟨u,hu,h'⟩ := exists_between ht.2
    have hs : Icc t u ⊆ Ioo 0 1 := Icc_subset_Ioo ht.1 h'
    rcases le_total (e u) E with hE|hE
    · exact hu.trans_le ((hi u ⟨ht.1.trans hu,h'⟩).symm.le.trans (hm hE))
    obtain ⟨s,hs',rfl⟩ := intermediate_value_Icc hu.le (hc.mono hs) (mem_Icc.mpr ⟨h.le,hE⟩)
    rw [hi s (hs hs')]
    exact hs'.1.lt_of_ne fun he ↦ h.ne (congrArg e he)
  · rintro ⟨ht,h⟩
    have hu : t ∈ Ioo 0 1 := ⟨ht,h.trans_le (hr E).2⟩
    exact ⟨hu,lt_of_not_ge fun h' ↦ h.not_ge ((hm h').trans_eq (hi t hu))⟩

/-- Lemma 6.5 (lem:return-work, eq:return-truncate). Tests in all,
respectively none, of the strict sublevel intervals give labels one
and zero. -/
theorem clipped {e v : ℝ → ℝ} (hr : ∀ E, v E ∈ Icc 0 1)
    (ht : ∀ E, {t ∈ Ioo 0 1 | e t < E} = Ioo 0 (v E)) (E : ℝ) :
    ((∀ t ∈ Ioo 0 1, e t < E) → v E = 1) ∧
    ((∀ t ∈ Ioo 0 1, E ≤ e t) → v E = 0) := by
  constructor
  · intro h
    refine (hr E).2.eq_of_not_lt ?_
    intro hu
    obtain ⟨t,ha,hb⟩ := exists_between hu
    have hx : t ∈ Ioo 0 1 := ⟨(hr E).1.trans_lt ha,hb⟩
    have hh : t ∈ Ioo 0 (v E) := (ht E) ▸
      (show t ∈ {t ∈ Ioo 0 1 | e t < E} from ⟨hx,h _ hx⟩)
    exact ha.not_gt hh.2
  · intro h
    refine ((hr E).1.eq_of_not_lt ?_).symm
    intro hu
    obtain ⟨t,ha,hb⟩ := exists_between hu
    have hh : t ∈ {t ∈ Ioo 0 1 | e t < E} := (ht E).symm ▸
      (show t ∈ Ioo 0 (v E) from ⟨ha,hb⟩)
    exact hh.2.not_ge (h _ hh.1)

/-- Lemma 6.5 (lem:return-work, below eq:return-truncate). Bound
the absolute values of all levels by the supremum on the original
physical domain, adjoining zero as in the manuscript. -/
theorem below_above (C : Comparison) (Ω : Set (Point C.m × Point C.k))
    (hΩ : C.D ⊆ Ω) (hB : Bornology.IsBounded (C.H '' Ω)) :
    let b := -1 - sSup ({0} ∪ (fun z ↦ |C.H z|) '' Ω)
    ∀ z ∈ C.E, b < z.2 ∧ z.2 < -b := by
  intro b z hz
  rw [C.levels] at hz
  obtain ⟨hy,u,hu,he⟩ := hz
  rw [C.fibers z.1 hy] at hu
  have hh : (z.1,u) ∈ C.DK := hu.2
  rw [C.restricted] at hh
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hB
  have hb : BddAbove ({0} ∪ (fun z ↦ |C.H z|) '' Ω) := by
    refine ⟨max 0 M,?_⟩
    rintro _ (h|⟨z,hz,rfl⟩)
    · rw [mem_singleton_iff.mp h]
      exact le_max_left _ _
    exact (hM _ ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  have h := le_csSup hb (Or.inr (mem_image_of_mem (fun z ↦ |C.H z|) (hΩ hh.1)))
  rw [he] at h
  dsimp only [b]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

#print axioms truncate
#print axioms clipped
#print axioms below_above

end DefinableGradient.Return.DiskWork
