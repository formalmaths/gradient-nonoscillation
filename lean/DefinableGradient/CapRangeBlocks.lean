module

public import DefinableGradient.CapRangeEnds
public import DefinableGradient.BandCellsArrays

/-! # Intervals and endpoint flags for the spherical cap -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels.BandCells ScalarCounts WithLp
variable (D : CapData) {O : Set (Point (D.C.m + 1))} {y : Point (D.C.m + 1)}
    {q l : ℕ} {h : Fin q → Point (D.C.m + 1) → ℝ}
    {s t : Fin l → Fin q} {σ τ : Fin l → Bool}

/-- Lemma 5.2 (lem:cap-components, eq:cap-blocks). Group exactly the
included point and band cells into consecutive runs. -/
theorem blocks (hO : O ∈ D.C.polarFamily) (hs : O ⊆ smallDomain D.C)
    (ho : ∀ x ∈ O, StrictMono (fun i ↦ h i x)) (hc : StackCompatible O h (jointRange D)) :
    ∃ (l : ℕ) (s t : Fin l → Fin q) (σ τ : Fin l → Bool),
      (∀ i, s i < t i ∨ s i = t i ∧ σ i = true ∧ τ i = true) ∧
      (∀ i j, i < j → t i < s j ∨ t i = s j ∧ τ i = false ∧ σ j = false) ∧
      ∀ x ∈ O, D.energies D.cap x = ⋃ i, runImage (h (s i) x) (h (t i) x) (σ i) (τ i) := by
  obtain ⟨A,B,hb,hi⟩ := included D hO hs hc
  obtain ⟨R,hr,hA,hB⟩ := codes A B hb
  obtain ⟨a,b,hab,hgap,hmem⟩ := runs hr
  obtain ⟨s,t,σ,τ,hl,hu⟩ := endpoints hab
  obtain ⟨h₁,h₂⟩ := endpoint_order hab hgap hl hu
  refine ⟨_,s,t,σ,τ,h₁,h₂,?_⟩
  intro x hx
  ext r
  obtain ⟨n,hn,hpos⟩ := locate (h := h) (x := x) (E := D.energies D.cap x) (ho x hx)
    (fun i ↦ ((hi x hx).1 i).trans (hA i).symm)
    (fun k v hv ↦ ((hi x hx).2 k v hv).trans (hB k).symm) r
  rw [hn,hmem,mem_iUnion]
  exact exists_congr fun i ↦ (run_image hl hu (fun i ↦ (hab i).2.1)
    (f := fun i ↦ h i x) hpos i).symm

/-- Lemma 5.2 (lem:cap-components, eq:cap-component-edges and
eq:cap-component-flags). Nonempty intervals, including isolated points. -/
theorem edges {a b : ℝ} {u v : Bool} (h : a < b ∨ a = b ∧ u = true ∧ v = true) :
    let I := runImage a b u v
    I.Nonempty ∧ a ≤ b ∧ I ⊆ Icc a b ∧ Ioo a b ⊆ I ∧
      (a ∈ I ↔ u = true) ∧ (b ∈ I ↔ v = true) := by
  intro I
  rcases h with h|⟨rfl,rfl,rfl⟩
  · obtain ⟨r,hr,hr'⟩ := exists_between h
    refine ⟨⟨r,Or.inl (Or.inl ⟨hr,hr'⟩)⟩,h.le,?_,fun _ hr ↦ Or.inl (Or.inl hr),?_,?_⟩
    · rintro x ((hx|⟨rfl,_⟩)|⟨rfl,_⟩)
      · exact ⟨hx.1.le,hx.2.le⟩
      · exact ⟨le_rfl,h.le⟩
      · exact ⟨h.le,le_rfl⟩
    · simp [I,runImage,h.ne]
    · simp [I,runImage,h.ne']
  · simp [I,runImage]

/-- Lemma 5.2 (lem:cap-components). Selecting the endpoint coordinates
gives continuous definable arrays, including the empty arrays. -/
theorem endpoint_array (hO : O ∈ D.C.polarFamily)
    (hd : ∀ i, D.C.S.DefScalar univ (h i)) (hh : ∀ i, ContinuousOn (h i) O)
    (s : Fin l → Fin q) :
    let f := fun x ↦ (toLp 2 (fun i ↦ h (s i) x) : Point l)
    D.C.S.DefMap O f ∧ ContinuousOn f O := by
  intro f
  refine ⟨array_def (Nat.succ_pos _) hO.2.1 (fun i ↦ scalar_on_base (hd (s i)) hO.2.1),?_⟩
  exact (PiLp.continuous_toLp 2 (fun _ : Fin l ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr (fun i ↦ hh (s i)))

#print axioms blocks
#print axioms edges
#print axioms endpoint_array

end DefinableGradient.Bands.Components
