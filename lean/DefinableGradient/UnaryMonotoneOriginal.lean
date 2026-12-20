module

public import DefinableGradient.ScalarMonotonicity
public import DefinableGradient.UnaryCoords
import Mathlib.Topology.Order.Monotone

/-! # The bounded right-hand limit used before differentiation over the point -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.54 (nri:s2:unary). On a common initial
interval each bounded coordinate has a finite limit by unary monotonicity. -/
theorem bounded_limit_original (S : OMinimal) {k : ℕ+} {a : ℝ} (ha : 0 < a)
    (u : ℝ → Point k) (hb : Bornology.IsBounded (u '' Ioo 0 a))
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0))) :
    ∃ z, Tendsto u (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨f,hf,he⟩ := extend_coords S u hu
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  have coord_limit (i : Fin k) : ∃ y, Tendsto (fun t ↦ u t i) (𝓝[>] 0) (𝓝 y) := by
    obtain ⟨b,hb,_,hm⟩ := ScalarCounts.right_monotonicity (hf i)
    let d := min a b
    have hd : 0 < d := lt_min ha hb.1
    have hdb : Ioo 0 d ⊆ Ioo 0 b := Ioo_subset_Ioo le_rfl (min_le_right _ _)
    have hda : Ioo 0 d ⊆ Ioo 0 a := Ioo_subset_Ioo le_rfl (min_le_left _ _)
    have heq (t) (ht : t ∈ Ioo 0 d) : f i t = u t i :=
      he i t ⟨ht.1,lt_min (hda ht).2 ((hdb ht).2.trans hb.2)⟩
    have hbound (t) (ht : t ∈ Ioo 0 d) : |f i t| ≤ C := by
      rw [heq t ht,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans (hC _ (mem_image_of_mem _ (hda ht)))
    have hbelow : BddBelow (f i '' Ioo 0 d) := ⟨-C,by
      rintro _ ⟨x,hx,rfl⟩
      exact (abs_le.mp (hbound x hx)).1⟩
    have habove : BddAbove (f i '' Ioo 0 d) := ⟨C,by
      rintro _ ⟨x,hx,rfl⟩
      exact (abs_le.mp (hbound x hx)).2⟩
    have hfi : ∃ y, Tendsto (f i) (𝓝[>] 0) (𝓝 y) := by
      rcases hm with hm | hm | hc
      · exact ⟨_,(hm.monotoneOn.mono hdb).tendsto_nhdsWithin_Ioo_right
          (nonempty_Ioo.mpr hd) hbelow⟩
      · exact ⟨_,(hm.antitoneOn.mono hdb).tendsto_nhdsWithin_Ioo_right
          (nonempty_Ioo.mpr hd) habove⟩
      · have hm : MonotoneOn (f i) (Ioo 0 d) := fun x hx y hy _ ↦
          (hc x (hdb hx) y (hdb hy)).le
        exact ⟨_,hm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hd) hbelow⟩
    obtain ⟨y,hy⟩ := hfi
    refine ⟨y,hy.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht using heq t ht
  choose y hy using coord_limit
  exact ⟨WithLp.toLp 2 y,tendsto_coords hy⟩

/-- Lemma 2.54 (nri:s2:unary). Apply the differentiation theorem over
the point after the monotone limits, then apply the product rule. -/
theorem unary_from_original_steps (hd : DifferentiationStatement) : UnaryStatement := by
  intro S k a ha u hb hu v hv
  obtain ⟨z,hz⟩ := bounded_limit_original S ha u hb hu
  obtain ⟨b,hba,hreg,hsmall⟩ := at_point hd S ha u hu hz
  exact ⟨b,hba,z,hreg,product_limit hv hba hreg hz hsmall⟩

#print axioms bounded_limit_original
#print axioms unary_from_original_steps
end DefinableGradient.Unary
