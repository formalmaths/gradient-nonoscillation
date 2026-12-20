module

public import DefinableGradient.CapEndGraph
public import DefinableGradient.FiberDifferentiation
public import DefinableGradient.FiberDiscard

/-! # Base derivatives at a reflected endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice
variable {Δ τ : Point j → ℝ}


/-- Lemma 5.3 (lem:cap-extension). Apply 2.53 to the reflected family.
At fixed t the change of parameter leaves the base variable unchanged. -/
theorem base_derivative (ho : IsOpen O) (hd : S.DefSet O) (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hg : DefGraph S (O ×ˢ Ioo 0 b) G) (ha : S.DefMap O A)
    (hl : ∀ y ∈ O, Tendsto (fun t ↦ G (y, reflect b w t)) (𝓝[>] 0) (𝓝 (A y))) :
    ∃ V, Generic.Good S O V ∧ ∀ y ∈ V,
      Tendsto (fun s ↦ ‖fderiv ℝ (fun u ↦ G (u, s)) y - fderiv ℝ A y‖)
        (𝓝[Ioo 0 b] w) (𝓝 0) := by
  have hs : tube O b ⊆ image2 concatenate O (singletonCoord '' Ioi 0) := by
    intro z hz
    exact ⟨(readPair z).1,hz.1,singletonCoord (readPair z).2,⟨_,hz.2.1,rfl⟩,pair_read z⟩
  have hf (y) (hy : y ∈ O) : Ioo 0 b ⊆ Ioi 0 ∧
      Ioo 0 b = {s ∈ Ioi 0 | concatenate y (singletonCoord s) ∈ tube O b} := by
    refine ⟨Ioo_subset_Ioi_self,?_⟩
    ext s
    change s ∈ Ioo 0 b ↔ s ∈ Ioi 0 ∧ concatenate y (singletonCoord s) ∈ tube O b
    rw [over]
    exact ⟨fun h ↦ ⟨h.1,hy,h⟩,fun h ↦ h.2.2⟩
  have hlim (y) (hy : y ∈ O) : (0 : ℝ) ∈ closure (Ioo 0 b) ∧
      Tendsto (fun s ↦ reflected G b w (concatenate y (singletonCoord s)))
        (𝓝[Ioo 0 b] 0) (𝓝 (A y)) := by
    rw [closure_Ioo hb.ne,nhdsWithin_Ioo_eq_nhdsGT hb]
    refine ⟨left_mem_Icc.mpr hb.le,?_⟩
    simp only [read_reflected]
    exact hl y hy
  obtain ⟨V,hv,hvo,hvd,_,_,_,_,he,_,_,h⟩ := Unary.differentiation_original S j l O ho hd
    (tube O b) hs (packed hd hg).1 _ _ (reflected_def hd hb hw hg) ha (fun _ ↦ Ioo 0 b) hf hlim
  refine ⟨V,⟨hv,hvo,hvd,Unary.dense_of_small_complement ho he⟩,fun y hy ↦ ?_⟩
  obtain ⟨_,_,_,hh⟩ := h y hy
  simp only [read_reflected] at hh
  have h' : Tendsto (fun t ↦ ‖fderiv ℝ (fun u ↦ G (u, reflect b w t)) y - fderiv ℝ A y‖)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hh
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt ht) (norm_nonneg _))
  simpa only [Function.comp_def,(reflection hb hw).2.1 _] using h'.comp (toward_zero hb hw)

#print axioms base_derivative

end DefinableGradient.Cap.Endpoint
