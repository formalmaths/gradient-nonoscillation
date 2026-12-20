module

public import DefinableGradient.CapRangeOriginal
public import DefinableGradient.RowsLimit
public import DefinableGradient.UnaryMonotoneOriginal

/-! # Both endpoints of a finite open interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}

/-- Lemma 5.3 (lem:cap-extension). The affine reparametrization θ. -/
def reflect (b w t : ℝ) := w + (1 - 2*w*b⁻¹)*t

/-- Lemma 5.3 (lem:cap-extension). Reflection preserves the open interval,
is its own inverse and exchanges the chosen endpoint and zero. -/
theorem reflection (hb : 0 < b) (hw : w = 0 ∨ w = b) :
    MapsTo (reflect b w) (Ioo 0 b) (Ioo 0 b) ∧ Function.Involutive (reflect b w) ∧
    reflect b w w = 0 ∧ ∀ t ∈ Ioo 0 b, |reflect b w t - w| = t := by
  rcases hw with rfl|rfl
  · have he : reflect b 0 = id := by ext; simp [reflect]
    rw [he]
    exact ⟨mapsTo_id _,fun _ ↦ rfl,rfl,fun _ ht ↦ by simpa using abs_of_pos ht.1⟩
  · have he (t) : reflect w w t = w - t := by unfold reflect; field_simp; ring
    refine ⟨?_,fun t ↦ by rw [he,he,sub_sub_cancel],by rw [he,sub_self],?_⟩
    · intro t ht
      rw [he]
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    · intro t ht
      rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht.1]

/-- Lemma 5.3 (lem:cap-extension). Fold the limit from inside the interval
at either endpoint into the right-hand limit at zero. -/
theorem toward_zero (hb : 0 < b) (hw : w = 0 ∨ w = b) :
    Tendsto (reflect b w) (𝓝[Ioo 0 b] w) (𝓝[>] 0) := by
  obtain ⟨hm,_,he,_⟩ := reflection hb hw
  have hc : Continuous (reflect b w) := by unfold reflect; fun_prop
  have h := hc.continuousWithinAt (x := w) (s := Ioo 0 b)
  rw [ContinuousWithinAt,he] at h
  exact tendsto_nhdsWithin_iff.mpr ⟨h,
    Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦ (hm ht).1⟩

/-- Lemma 5.3 (lem:cap-extension, eq:cap-oscillation). The approach filters
are nontrivial, including the endpoint b. -/
theorem approaches (hb : 0 < b) (hw : w = 0 ∨ w = b) (hy : y ∈ O) :
    NeBot (𝓝[Ioo 0 b] w) ∧ NeBot (𝓝[O ×ˢ Ioo 0 b] (y,w)) := by
  have hw' : w ∈ closure (Ioo 0 b) := by
    rw [closure_Ioo hb.ne]
    rcases hw with rfl|rfl
    · exact left_mem_Icc.mpr hb.le
    · exact right_mem_Icc.mpr hb.le
  rw [← mem_closure_iff_nhdsWithin_neBot,← mem_closure_iff_nhdsWithin_neBot,closure_prod_eq]
  exact ⟨hw',subset_closure hy,hw'⟩

#print axioms reflect
#print axioms reflection
#print axioms toward_zero
#print axioms approaches

end DefinableGradient.Cap.Endpoint
