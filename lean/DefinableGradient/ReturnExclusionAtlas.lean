module

public import DefinableGradient.ReturnExclusionAtlasSmooth

/-! # The common cap atlas and its energy components in Proposition 6.8 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-cap-level through
eq:return-component-arc). First fix the common complexity, inverse
label and minimizing selector. For each cap intersect the open sets
from Lemmas 5.4 and 5.2 with the field-error domain. The smooth
selected rows are written as the coordinates of the same triple. -/
theorem atlas (D : CapData) {O₀ : Set (Point (D.C.m + 1))}
    (hO₀ : O₀ ∈ D.C.polarFamily) (ho₀ : IsOpen O₀) :
    ∃ (n : ℕ+) (S : AtlasInput D → ℝ) (f : AtlasInput D → AtlasTriple D),
      AtlasGraph D (singletonCoord ∘ S) ∧ MapsTo S D.attained (Ico 0 (1 / 4)) ∧
      AtlasGraph D (Levels.triple ∘ f) ∧ (∀ z ∈ D.attained, ‖(f z).1‖ = 1) ∧
    ∀ ν ∈ D.parameters, ∃ O ∈ D.C.polarFamily, IsOpen O ∧ O ⊆ O₀ ∧
    ∃ (j l : ℕ) (F : Fin j → Point (D.C.m + 1) × ℝ → ℝ) (I : Fin l → Point (D.C.m + 1) → Set ℝ),
      let H := O ×ˢ Ioo 0 ν.2
      let G := fun z ↦ (WithLp.toLp 2 (fun i ↦ F i z) : Point j)
      let X := fun i z ↦ f (ν, z.1, F i z)
      j ≤ n.val ∧ (ContDiffOn ℝ 2 G H ∧ Cap.DefGraph D.C.S H G) ∧
      (∀ i, ContDiffOn ℝ 2 (F i) H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ F i)) ∧
      (∀ i, (∀ y ∈ O, (I i y).Nonempty ∧ Convex ℝ (I i y)) ∧
        Return.DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ O ∧ z.2 ∈ I i z.1}) ∧
      (∀ y ∈ D.C.polarDomain, ∀ E ∈ D.energies (D.capAt ν) y,
        f (ν, y, E) ∈ D.level ν y E ∧
          ∀ x ∈ D.level ν y E, cost D y (f (ν, y, E)) ≤ cost D y x) ∧
      (∀ y ∈ O, (⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2) ⊆ D.energies (D.capAt ν) y ∧
        (D.energies (D.capAt ν) y \ ⋃ i, (fun s ↦ F i (y, s)) '' Ioo 0 ν.2).encard ≤ n.val) ∧
      (∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
        0 < deriv (fun t ↦ F i (y, t)) s ∧ S (ν, y, F i (y, s)) = s) ∧
      (∀ i, ContDiffOn ℝ 2 (fun z ↦ (X i z).1) H ∧
        ContDiffOn ℝ 2 (fun z ↦ (X i z).2.1) H ∧ ContDiffOn ℝ 2 (fun z ↦ (X i z).2.2) H) ∧
      (∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
        let v := deriv (fun t ↦ (X i (y, t)).1) s
        let x := X i (y, s)
        ‖v‖ ≤ 2 * D.C.k.val ∧ deriv (fun t ↦ F i (y, t)) s = D.L.a y * ⟪x.2.2, v⟫ ∧
        gradient (fun u ↦ F i (u, s)) y =
          x.2.1 + D.L.a y • toEuclideanLin (jacobian (fun u ↦ (X i (u, s)).1) y)ᵀ x.2.2) ∧
      (∀ y ∈ O, D.energies (D.capAt ν) y = ⋃ i, I i y) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ times D.C O → J.Nonempty →
        MapsTo D.C.ω J (D.capAt ν) → ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t) := by
  obtain ⟨d,p,ht⟩ := transforms D
  obtain ⟨n,f,S,hf,hunit,hS,hmap,h⟩ := cap_atlas_original D _ d p ht
  refine ⟨n,S,f,hS,hmap,hf,hunit,?_⟩
  intro ν hν
  obtain ⟨U,hU,hu,_,j,r,α,β,g,F,hn,_,_,_,_,_,_,hmin,hpieces,hbands,hF,_,hder,_⟩ := h ν hν
  obtain ⟨V,hV,hv,l,I,hI⟩ := components D hν
  let O := O₀ ∩ (U ∩ V)
  have hfamily := PolarTests.complete D.C
  have hO : O ∈ D.C.polarFamily := hfamily.inter_mem hO₀ (hfamily.inter_mem hU hV)
  have hOU : O ⊆ U := inter_subset_right.trans inter_subset_left
  have hOV : O ⊆ V := inter_subset_right.trans inter_subset_right
  obtain ⟨hcomp,he,harc⟩ := hI O hOV hO.2.1
  obtain ⟨hG,hG'⟩ := band_array D hO.2.1 hOU (fun i ↦ ⟨(hF i).1,(hF i).2.1⟩)
  have hr (y) (hy : y ∈ U) := ranges (e := fun i s ↦ F i (y, s)) hn (hpieces y hy)
    (fun i ↦ (hbands i y hy).2.1)
  have hθ (i) (z) (hz : z ∈ U ×ˢ Ioo 0 ν.2) : ‖(f (ν,z.1,F i z)).1‖ = 1 :=
    hunit _ ⟨hν,hU.1 hz.1,(hr z.1 hz.1).1 (mem_iUnion.mpr ⟨i,z.2,hz.2,rfl⟩)⟩
  have hc (i y) (hy : y ∈ U) (s) (hs : s ∈ Ioo 0 ν.2) :=
    hder i y hy s hs _ (fun z ↦ (f (ν,z.1,F i z)).1) (hθ i) (fun _ _ ↦ rfl) rfl
  refine ⟨O,hO,ho₀.inter (hu.inter hv),inter_subset_left,j,l,F,I,by omega,hG,hG',hcomp,
    fun y hy E hE ↦ minimum_on_level D hE (hmin y hy E hE),
    fun y hy ↦ hr y (hOU hy),?_,?_,?_,he,harc⟩
  · exact fun i y hy s hs ↦ ⟨(hc i y (hOU hy) s hs).2.1,(hbands i y (hOU hy)).2.2 s hs⟩
  · exact fun i ↦ selected_data D (ν := ν) (f := f) (g := F i) hOU (hF i).2.2
  · exact fun i y hy s hs ↦ ⟨(hc i y (hOU hy) s hs).1,(hc i y (hOU hy) s hs).2.2⟩

#print axioms atlas

end DefinableGradient.Polar.Exclusion
