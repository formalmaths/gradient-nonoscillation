module

public import DefinableGradient.CoverOnBase
public import DefinableGradient.CoverWithAxes
public import DefinableGradient.CoverVerticalPiece
public import DefinableGradient.CoverReduction
public import DefinableGradient.CoverBands

/-! # From open Whitney pieces to finite global graph covers -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal Minimum Formula

/-- Lemma 2.37 (pre:cover), alternative codimension-one induction. Choose
local axes on the smooth sheets and enumerate again in each chosen axis.
The exceptional bases at both stages are treated by the same induction. -/
theorem hypersurface_whitney (S : OMinimal)
    (hw : ∀ m : ℕ, 2 ≤ m → ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) D) :
    ∀ (m : ℕ), 1 ≤ m → ∀ E : Set (Point (m + 1)), S.DefSet E → interior E = ∅ →
      ProjectionPieces S (Nat.lt_succ_self m) E := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    intro E hd hi
    exact curve_projections (Nat.lt_succ_self 1) le_rfl hd (by simpa using dim_of_empty hi)
  | succ m hm ih =>
    intro E hd hi
    have hbase : ∀ D : Set (Point (m + 1)), S.DefSet D → interior D = ∅ →
        ProjectionPieces S (Nat.lt_succ_self (m + 1)) {z | fstCoord (m + 1) 1 z ∈ D} :=
      fun D hD hi ↦ cylinder (ih D hD hi)
    have hver (A : Set (Point (m + 1 + 1))) (K : ℝ) (hk : 0 ≤ K) (ha : S.DefSet A)
        (ht : ∀ z ∈ A, LocalVertical A K z) : ProjectionPieces S (Nat.lt_succ_self (m + 1)) A := by
      apply by_sheets hm.step ha (local_vertical_finite ha ht) hbase
      intro V hv ho f hf hc
      apply vertical_piece hm.step hk ha ht hv ho hf hc.continuousOn
      intro D hD hop
      obtain ⟨T,hT,hh,hs⟩ := hw _ (Nat.succ_le_succ hm) D hD hop
      exact ⟨T,hT,fun W h ↦ ⟨(hh W h).2.1,(hh W h).1,(hh W h).2.2⟩,hs⟩
    obtain ⟨B,T,hB,hbi,hT,_,hfin,hs⟩ := thin_part hm.step hd hi
    refine (ProjectionPieces.union ?_ (hbase B hB hbi)).mono hs
    apply by_sheets hm.step hT hfin hbase
    intro V hv ho f hf hc
    have hdef : S.DefScalar V f := S.defMap_subset hm.step one_pos hf hv (subset_univ _)
    exact ⟨∅, (by simpa using S.difference hv hv),interior_empty,
      (graph_with_axes ho hdef hc hver).mono (image_mono (fun _ h ↦ h.1))⟩

/-- Lemma 2.37 (pre:cover). All dimensions, including j = 0, after
the reduction to the dense Whitney property for open sets. -/
theorem projections_of_whitney {S : OMinimal} {n j : ℕ} {E : Set (Point n)}
    (hj : j < n) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hw : ∀ m : ℕ, 2 ≤ m → ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) D) : ProjectionPieces S hj E := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have hfin := dimension_zero_finite hd (by simpa using he)
    let F := fun x : Point n ↦ ({x} : Set (Point n))
    refine ⟨F '' E,hfin.image _,fun x hx ↦ ⟨_,mem_image_of_mem F hx,mem_singleton x⟩,?_⟩
    rintro _ ⟨x,_,rfl⟩
    refine ⟨?_,LinearIsometryEquiv.refl ℝ _,0,le_rfl,?_⟩
    · have hi : Formula.Tuple (fun z : Point n ↦ z) := fun i ↦ Formula.coord i
      have hx : Formula.Tuple (fun _ : Point n ↦ x) := fun i ↦ Formula.const (x i)
      exact hi.eq hx S
    · rintro y (rfl : y = x) z (rfl : z = y)
      simp
  rcases eq_or_lt_of_le (show 1 ≤ j from h) with rfl | hhigh
  · exact curve_projections hj le_rfl hd (by simpa using he)
  exact projection_descent hj hhigh hd he
    (fun m hm ↦ hypersurface_whitney S hw m (by omega))

/-- Lemma 2.37 (pre:cover). Intersect the pieces with the original set
to remove excess from closures and exceptional cylinders. -/
theorem ProjectionPieces.exact_union {S : OMinimal} {n j : ℕ} {E : Set (Point n)}
    {hj : j < n} (hp : ProjectionPieces S hj E) (hd : S.DefSet E) :
    ∃ P : Set (Set (Point n)), P.Finite ∧ ⋃₀ P = E ∧
      ∀ W ∈ P, S.DefSet W ∧ ∃ (U : Point n ≃ₗᵢ[ℝ] Point n) (L : ℝ), 0 ≤ L ∧
        ∀ x ∈ W, ∀ y ∈ W,
          ‖x - y‖ ≤ L * ‖toLp 2 (fun i : Fin j ↦ (U (x - y)) (i.castLE hj.le))‖ := by
  obtain ⟨T,hT,hc,ht⟩ := hp
  let F := fun W ↦ E ∩ W
  refine ⟨F '' T,hT.image _,Subset.antisymm ?_ ?_,?_⟩
  · rintro x ⟨_,⟨W,_,rfl⟩,hx⟩
    exact hx.1
  · intro x hx
    obtain ⟨W,hW,hxW⟩ := hc x hx
    exact ⟨_,mem_image_of_mem F hW,hx,hxW⟩
  · rintro _ ⟨W,hW,rfl⟩
    obtain ⟨hdef,U,L,hL,h⟩ := ht W hW
    exact ⟨(show Test S (fun x ↦ x ∈ E) from hd).conj
      (show Test S (fun x ↦ x ∈ W) from hdef),U,L,hL,fun x hx y hy ↦ h x hx.2 y hy.2⟩

/-- Lemma 2.37 (pre:cover). Extract heights on the projected pieces
and extend them to the entire base. -/
theorem graph_cover_of_whitney
    (hw : ∀ S : OMinimal, ∀ m : ℕ, 2 ≤ m → ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) D) : GraphCoverStatement := by
  intro S n j E hd he hj
  obtain ⟨P,hP,hcov,hpieces⟩ := (projections_of_whitney hj hd he (hw S)).exact_union hd
  have hp : ProjectionPieces S hj E :=
    ⟨P,hP,fun _ hx ↦ mem_sUnion.mp (hcov.symm ▸ hx),hpieces⟩
  exact hp.cover

#print axioms projections_of_whitney
#print axioms ProjectionPieces.exact_union
#print axioms hypersurface_whitney
#print axioms graph_cover_of_whitney

end DefinableGradient.Cover
