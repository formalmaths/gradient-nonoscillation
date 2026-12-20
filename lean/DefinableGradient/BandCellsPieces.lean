module

public import DefinableGradient.BandCellsBounded

/-! # Ordered interval and graph lists covering the entire fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {d q : ℕ} {V : Set (Point d)} {A : Set (Point (d + 1))}
  {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders and
eq:parameter-fibres). Enumerate precisely the bands and sections lying
in L. The same indices work for all base points of V. -/
theorem selected_pieces (hv : V.Nonempty)
    (hb : ∀ x ∈ V, Bornology.IsBounded {t : ℝ | concatenate x (singletonCoord t) ∈ A})
    (ho : ∀ x ∈ V, StrictMono (fun i ↦ h i x)) (hc : StackCompatible V h A) :
    ∃ (r s : ℕ) (a b : Fin r → Fin q) (g : Fin s ↪o Fin q) (e : Fin r ↪o Fin (q + 1)),
      (∀ i x v, InBand h (e i) x v ↔ v ∈ Ioo (h (a i) x) (h (b i) x)) ∧
      ∀ x ∈ V, Pieces {t : ℝ | concatenate x (singletonCoord t) ∈ A}
        (fun i ↦ h (a i) x) (fun i ↦ h (b i) x) (fun j ↦ h (g j) x) := by
  obtain ⟨s,g,hg⟩ := ordered_indices {j | stackSection V h j ⊆ A}
  obtain ⟨r,e,he⟩ := ordered_indices {k | stackBand V h k ⊆ A}
  have hB (i) : stackBand V h (e i) ⊆ A := he.subset (mem_range_self i)
  have hG (j) : stackSection V h (g j) ⊆ A := hg.subset (mem_range_self j)
  obtain ⟨a,b,hab,hle,hi⟩ := adjacent_sections (h := h) e
    (fun i ↦ interior_cut hv hb (hB i))
  refine ⟨r,s,a,b,g,e,hi,fun x hx ↦ ⟨fun i ↦ ho x hx (hab i),
    fun i j hij ↦ (ho x hx).monotone (hle i j hij),(ho x hx).comp g.strictMono,?_,?_⟩⟩
  · intro j hj
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hj
    exact in_band_ne_height (ho x hx) ((hi i x _).mpr hi') (g j) rfl
  · ext v
    constructor
    · intro hv
      rcases section_or_cut (h := h) x v (ho x hx) with ⟨j,rfl⟩ | ⟨k,hl,hr⟩
      · right
        have hj : j ∈ range g := by
          rw [hg]
          exact (hc.1 j).resolve_right fun hd ↦
            disjoint_left.mp hd ⟨x,hx,rfl⟩ hv
        obtain ⟨i,rfl⟩ := hj
        exact mem_range_self i
      · left
        have hk : InBand h k x v :=
          ⟨fun i hi ↦ hl i (by omega),fun i hi ↦ hr i hi.ge⟩
        have he' : k ∈ range e := by
          rw [he]
          exact (hc.2 k).resolve_right fun hd ↦
            disjoint_left.mp hd ⟨x,hx,v,hk,rfl⟩ hv
        obtain ⟨i,rfl⟩ := he'
        exact mem_iUnion.mpr ⟨i,(hi i x v).mp hk⟩
    · rintro (hv|⟨j,rfl⟩)
      · obtain ⟨i,hv⟩ := mem_iUnion.mp hv
        exact hB i ⟨x,hx,v,(hi i x v).mpr hv,rfl⟩
      · exact hG j ⟨x,hx,rfl⟩

#print axioms selected_pieces

end DefinableGradient.Levels.BandCells
