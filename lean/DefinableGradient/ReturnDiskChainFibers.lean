module

public import DefinableGradient.ReturnDiskChainSmooth

/-! # Finite exceptional fibers on a member of the base family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {e : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {D : Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-chain). The dimension theorem
for a single real fiber gives finite exceptions off a lower-dimensional
set of bases. Completeness excludes that set from the family. -/
theorem smooth_fibers (hv : V ∈ C.T) (ho : IsOpen V)
    (hd : Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e))
    (hm : ∀ y ∈ V, ∀ t ∈ T₀, (y, e (y, t)) ∈ C.E) :
    ∃ X ∈ C.T, ∃ D ⊆ V ×ˢ T₀, IsOpen D ∧ DefProduct C.S D ∧
      ContDiffOn ℝ 1 (fun z ↦ C.f (z.1, e z)) D ∧
      ∀ y ∈ X, {t ∈ T₀ | (y, t) ∉ D}.Finite := by
  obtain ⟨A,ha,hc⟩ := smooth_label C hv ho hd hm
  have hvd := (C.family.members _ hv).2
  have hB := unit_domain C.m.pos hvd
  obtain ⟨B,hb,hi,hf⟩ := Cover.vertical_exceptional
    (C.S.difference hB ha.defSet) (Boundary.small_interior _ ha.exceptional)
  have hsmall : V ∩ B ∉ C.T := by
    intro h
    have hi' : interior (V ∩ B) = ∅ := subset_empty_iff.mp
      ((interior_mono inter_subset_right).trans hi.subset)
    exact (Boundary.small_of_interior _ hi').ne (C.family.full _ h)
  have hdef : C.S.DefSet (V ∩ B) :=
    (show Test C.S (fun x ↦ x ∈ V) from hvd).conj (show Test C.S (fun x ↦ x ∈ B) from hb)
  have hmem := (C.family.choice _ (inter_subset_left.trans (C.family.members _ hv).1)
    hdef).resolve_left hsmall
  have hs : Cap.pair ⁻¹' A ⊆ V ×ˢ T₀ := by
    intro z hz
    obtain ⟨w,hw,he⟩ := ha.sub hz
    exact (splitHomeo C.m).injective (show splitHomeo C.m w = splitHomeo C.m z from he) ▸ hw
  refine ⟨_,C.family.inter_mem hv hmem,Cap.pair ⁻¹' A,hs,
    ha.op.preimage (splitHomeo C.m).continuous,?_,hc,?_⟩
  · unfold DefProduct
    rw [image_preimage_eq A (show Function.Surjective (@Cap.pair C.m) from
      (splitHomeo C.m).surjective)]
    exact ha.defSet
  · rintro y ⟨hy,_,hnot⟩
    exact (hf y (fun h ↦ hnot ⟨hy,h⟩)).subset fun t ht ↦
      ⟨mem_image_of_mem Cap.pair (show (y,t) ∈ V ×ˢ T₀ from ⟨hy,ht.1⟩),ht.2⟩

#print axioms smooth_fibers

end DefinableGradient.Return.DiskWork
