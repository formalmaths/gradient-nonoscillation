module

public import DefinableGradient.RankBounds
public import DefinableGradient.GenericSmooth
public import DefinableGradient.TransferBase
public import DefinableGradient.FrameTest
public import DefinableGradient.AmbientMetric

/-! # Simultaneous smooth restrictions for a complete open type -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace FrameSmooth
variable {𝓢 : OMinimal} {m n a d : ℕ} {U V : Set (Point m)} {J : Set ℝ}
    {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}

/-- Lemma 2.46 (nri:s2:frame). The complement of a dense open definable
restriction inside the original open domain is too small for the type. -/
theorem visits (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hu : 𝓢.DefSet U) (hl : J ∩ b ⁻¹' U ∈ 𝓓) (hg : Generic.Good 𝓢 U V) :
    J ∩ b ⁻¹' V ∈ 𝓓 := by
  have hd : 𝓢.DefSet (U \ V) :=
    (show Test 𝓢 (fun u ↦ u ∈ U) from hu).conj
      (show Test 𝓢 (fun u ↦ u ∈ V) from hg.defSet).neg
  have hx := (hb _ hd).2 hg.exceptional
  refine ht.upward (ht.inter hl hx) ?_ inter_subset_left
  rintro t ⟨⟨hj,ht⟩,_,he⟩
  exact ⟨hj,by_contra fun h ↦ he ⟨hj,ht,h⟩⟩

/-- Lemma 2.46 (nri:s2:frame), generic smoothness of a finite tuple. -/
theorem smooth (hm : 0 < m) (hn : 0 < n) (ho : IsOpen U) (hu : 𝓢.DefSet U)
    {F : Point m → Point n} (hf : 𝓢.DefMap U F) (j : ℕ) :
    ∃ V, Generic.Good 𝓢 U V ∧ ContDiffOn ℝ j F V := by
  obtain ⟨V,hv,hs⟩ := Generic.good_finite ho hu
    (P := fun i : Fin n ↦ fun V ↦ ContDiffOn ℝ j (fun u ↦ F u i) V)
    (fun i ↦ Generic.scalar_smooth hm ho hu (RankAux.coord_def hm hn hf i) j)
    (fun _ _ _ h hc ↦ hc.mono h)
  exact ⟨V,hv,contDiffOn_euclidean.mpr hs⟩

def pack (a d : ℕ) : Matrix (Fin a) (Fin d) ℝ →L[ℝ] Point (a * d) :=
  LinearMap.toContinuousLinearMap {
    toFun := flatten, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

def readMatrix (a d : ℕ) : Point (a * d) →L[ℝ] Matrix (Fin a) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := unflat a d, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

theorem unpack_matrix (F : Point m → Matrix (Fin a) (Fin d) ℝ) :
    readMatrix a d ∘ (flatten ∘ F) = F :=
  funext fun x ↦ unflat_flatten (F x)

/-- Lemma 2.46 (nri:s2:frame). This also applies to the projected,
normalized frame, without needing a global differentiability result. -/
theorem smooth_matrix (hm : 0 < m) (ha : 0 < a) (hd : 0 < d)
    (ho : IsOpen U) (hu : 𝓢.DefSet U) {F : Point m → Matrix (Fin a) (Fin d) ℝ}
    (hf : 𝓢.DefMap U (flatten ∘ F)) (j : ℕ) :
    ∃ V, Generic.Good 𝓢 U V ∧ ContDiffOn ℝ j F V := by
  obtain ⟨V,hv,hs⟩ := smooth hm (Nat.mul_pos ha hd) ho hu hf j
  exact ⟨V,hv,by simpa only [unpack_matrix] using
    (readMatrix a d).contDiff.comp_contDiffOn hs⟩

theorem cap_range (U : Set (Point m)) (u : Point m) :
    cappedDistance U u ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(TransferBase.le_cap _ _ _).mpr ⟨zero_le_one,fun _ _ ↦ norm_nonneg _⟩,
    ((TransferBase.le_cap _ _ _).mp le_rfl).1⟩

theorem cap_mono (hs : U ⊆ V) (u : Point m) : cappedDistance U u ≤ cappedDistance V u := by
  obtain ⟨h,h'⟩ := (TransferBase.le_cap U u _).mp le_rfl
  exact (TransferBase.le_cap _ _ _).mpr ⟨h,fun v hv ↦ h' v (compl_subset_compl.mpr hs hv)⟩

#print axioms visits
#print axioms smooth
#print axioms pack
#print axioms readMatrix
#print axioms unpack_matrix
#print axioms smooth_matrix
#print axioms cap_range
#print axioms cap_mono
end FrameSmooth

end DefinableGradient.NormalChart
