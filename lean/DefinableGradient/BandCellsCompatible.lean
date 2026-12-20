module

public import DefinableGradient.BandCellsFrontiers

/-! # A compatible finite stack without a filter restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Simultaneous refinement by incidences
with the section and band cells. On every fiber the intervals between
successive sections miss all the frontiers. -/
theorem fixed_incidence (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i))
    (hh : ∀ i, S.DefScalar univ (h i))
    (hs : ∀ x ∈ U, StrictMono (fun i ↦ h i x) ∧ range (fun i ↦ h i x) = boundaries A x) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∀ i, StackCompatible V h (A i) := by
  let sec := fun i j ↦ {x ∈ U | concatenate x (singletonCoord (h j x)) ∈ A i}
  let band := fun i k ↦ {x ∈ U | ∃ v, InBand h k x v ∧ concatenate x (singletonCoord v) ∈ A i}
  let test := fun a : ι × (Fin q ⊕ Fin (q+1)) ↦ Sum.elim (sec a.1) (band a.1) a.2
  have hdef (a) : S.DefSet (test a) := by
    rcases a with ⟨i,j|k⟩
    · exact section_incidence_def (ha i) (fun j ↦ scalar_on_base (hh j) hu) j
    · exact band_incidence_def (ha i) hu (fun j ↦ scalar_on_base (hh j) hu) k
  obtain ⟨F,hF,hp,hc⟩ := incidence_parts hu test hdef
  refine ⟨F,hF,hp,?_⟩
  intro V hv
  have hV := (hp.1 V hv).1
  obtain ⟨hd,hx⟩ := hc V hv
  refine ⟨hd,fun i ↦ ⟨?_,?_⟩⟩
  · intro j
    rcases hx (i,.inl j) with hj|hj
    · left
      rintro _ ⟨x,hx,rfl⟩
      exact (hj hx).2
    · right
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ hz
      exact disjoint_left.mp hj hx ⟨hV hx,hz⟩
  · intro k
    rcases hx (i,.inr k) with hk|hk
    · left
      rintro _ ⟨x,hx,v,hv,rfl⟩
      obtain ⟨w,hw,hwA⟩ := (hk hx).2
      apply (band_constancy (A := A i) (hs x (hV hx)).1 _ hw hv).mp hwA
      intro z hz
      change z ∈ range (fun i ↦ h i x)
      rw [(hs x (hV hx)).2]
      exact mem_iUnion.mpr ⟨i,hz⟩
    · right
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,v,hv,rfl⟩ hz
      exact disjoint_left.mp hk hx ⟨hV hx,v,hv,hz⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders). The finite
definable base partition and compatibility part of the cylindrical
decomposition, before smooth refinement. -/
theorem stack_partition (hd : 0 < d) (hu : S.DefSet U) (ha : ∀ i, S.DefSet (A i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point d → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧
        ∀ i, StackCompatible V h (A i) := by
  obtain ⟨F,hF,hp,hc⟩ := frontier_sections hd hu ha
  apply refine_parts hF hp
  intro V hv
  obtain ⟨hd,q,h,hh,hs⟩ := hc V hv
  obtain ⟨G,hG,hg,hv⟩ := fixed_incidence hd ha hh hs
  refine ⟨G,hG,hg,fun W hw ↦ ⟨(hv W hw).1,q,h,hh,?_,(hv W hw).2⟩⟩
  exact fun x hx ↦ (hs x ((hg.1 W hw).1 hx)).1

#print axioms fixed_incidence
#print axioms stack_partition

end DefinableGradient.Levels.BandCells
