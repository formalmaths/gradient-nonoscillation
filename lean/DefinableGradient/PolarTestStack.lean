module

public import DefinableGradient.PolarTestDomain
public import DefinableGradient.ScalarStack

/-! # The open base of a polar cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

open ScalarCounts Levels.BandCells
variable {E : Set (Point (C.m + 1))}

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). Select a base
cell by complete open type, taking its open part. The decomposition
respects E and the positive cylinder simultaneously. -/
theorem open_stack (he : C.S.DefSet E) :
    ∃ W ∈ C.baseFamily, IsOpen W ∧ ∃ (q : ℕ) (h : Fin q → Point C.m → ℝ),
      (∀ i, C.S.DefScalar W (h i)) ∧ (∀ i, ContDiffOn ℝ 1 (h i) W) ∧
      (∀ x ∈ W, StrictMono (fun i ↦ h i x)) ∧
      StackCompatible W h E ∧ StackCompatible W h C.polarDomain := by
  let A : Bool → Set (Point (C.m + 1)) := fun i ↦ if i then C.polarDomain else E
  have ha : ∀ i, C.S.DefSet (A i) := by
    rintro (_|_)
    · exact he
    · exact (domain_data C).2
  have hb (t) (ht : t ∈ C.𝓙) : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
  obtain ⟨t,ht⟩ := ne_empty_iff_nonempty.mp (show C.𝓙 ≠ ∅ from
    fun he ↦ C.time.proper (he ▸ C.visits.1))
  have hu : C.𝓙 ∩ C.B ⁻¹' C.U ∈ C.𝓓 := C.time.upward C.visits.1
    (fun t h ↦ ⟨h,hb t h⟩) (inter_subset_left.trans (C.time.domain C.visits.1))
  obtain ⟨F,hF,hp,hc⟩ := polar_stacks C.base.2 ⟨_,hb t ht⟩ ha
  obtain ⟨V,hv,h⟩ := C.toNormal.select_cell hu hF hp (fun W hw ↦ (hc W hw).1)
  obtain ⟨hd,q,f,hf,hs,ho,ha'⟩ := hc V hv
  have hi := C.S.interior_def hd
  have hl : C.𝓙 ∩ C.B ⁻¹' interior V ∈ C.𝓓 := by
    rcases Nat.eq_zero_or_pos C.m with hm|hm
    · have : Subsingleton (Point C.m) := by rw [hm]; infer_instance
      simpa only [(hp.1 V hv).2.eq_univ,interior_univ] using h
    have hsmall := (C.complete _ (C.S.difference hd hi)).2
      (dimension_diff_interior_lt (m := ⟨C.m,hm⟩) V)
    refine C.time.upward (C.time.inter h hsmall) ?_ (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
    exact fun _ ht ↦ ⟨ht.1.1,by_contra (fun hn ↦ ht.2.2 ⟨ht.1.1,ht.1.2,hn⟩)⟩
  exact ⟨_,⟨interior_subset.trans (hp.1 V hv).1,hi,hl⟩,isOpen_interior,q,f,
    fun i ↦ scalar_on_base (hf i) hi,fun i ↦ ((hs i).mono interior_subset).of_le (by norm_num),
    fun x hx ↦ ho x (interior_subset hx),(ha' false).restrict interior_subset,
    (ha' true).restrict interior_subset⟩

#print axioms open_stack

end DefinableGradient.Excursions.PolarTests
