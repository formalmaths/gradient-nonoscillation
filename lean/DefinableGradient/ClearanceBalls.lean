module

public import DefinableGradient.FrameWeighted
public import DefinableGradient.Access
public import DefinableGradient.Family
public import DefinableGradient.AmbientMetric
public import DefinableGradient.ScalarVelocity

/-! # Persistence at all radii on the width scale -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Width
open OMinimal Formula Minimum FrameWeighted

variable (C : Width)

/-- Lemma 3.8 (lem:clearance), every family member has a nonempty frontier
since it is nonempty and misses zero. -/
theorem member_wall {E} (hE : E ∈ C.family) : IsWall C.S (frontier E) := by
  obtain ⟨y,hy⟩ := C.complete_family.member_nonempty hE
  obtain ⟨z,hz,_⟩ := TransferBase.crossing (U := E) (u := y) (v := 0)
    (fun h ↦ C.avoidsOrigin (hE.1 (h.mp hy)))
  exact TransferBase.frontier_wall hE.2.1 ⟨z,hz⟩

/-- Lemma 3.8(ii) (lem:clearance, eq:clear-persist), the precise strict
distance test on the right and the inclusion on the left. -/
theorem cleared_balls {R : ℝ} (hr : 0 < R) {E} (hE : E ∈ C.family) :
    {y ∈ E | R * C.a y < Metric.infDist y (frontier E)} ∈ C.family ∧
    {y ∈ E | R * C.a y < Metric.infDist y (frontier E)} ⊆
      {y ∈ E | Metric.closedBall y (R * C.a y) ⊆ E} := by
  have hw := C.member_wall hE
  have ha : C.S.DefScalar E C.a :=
    C.S.defMap_subset C.positiveDim one_pos C.width.2.2 hE.2.1 hE.1
  have hd := OMinimal.width_test ha (fun _ hy ↦ C.width.2.1 _ (hE.1 hy)) hw (inv_pos.mpr hr)
  simp only [lt_inv_mul_iff₀ hr] at hd
  constructor
  · refine ⟨fun _ h ↦ hE.1 h.1,hd,C.time.upward (C.time.inter hE.2.2
      (C.cleared _ hw _ (inv_pos.mpr hr))) ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    exact fun t ht ↦ ⟨ht.1.1,ht.1.2,(lt_inv_mul_iff₀ hr).mp ht.2.2⟩
  rintro y ⟨hy,hl⟩
  refine ⟨hy,fun z hz ↦ ?_⟩
  by_contra hn
  obtain ⟨w,hw',hd'⟩ := TransferBase.crossing (U := E) (u := y) (v := z)
    (fun h ↦ hn (h.mp hy))
  exact hl.not_ge ((Metric.infDist_le_dist_of_mem hw').trans
    (hd'.trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hz)))

/-- Lemma 3.8(ii) (lem:clearance), persistence on all closed balls of the width scale. -/
theorem persistence_original : C.Persistence := by
  intro R hr E hE
  obtain ⟨hd,hs⟩ := C.cleared_balls hr hE
  exact ⟨_,hd,fun _ hy ↦ (hs hy).2⟩

/-- Lemma 3.8 (lem:clearance), simultaneous restriction to finitely many
coordinate tests by finite intersection in the complete family. -/
theorem common {ι : Type} [Finite ι] {P : ι → Point C.m → Prop}
    (h : ∀ i, ∃ D ∈ C.family, ∀ x ∈ D, P i x) :
    ∃ D ∈ C.family, ∀ x ∈ D, ∀ i, P i x := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  suffices hs : ∀ s : Finset ι, ∃ D ∈ C.family, ∀ x ∈ D, ∀ i ∈ s, P i x by
    obtain ⟨D,hD,hp⟩ := hs Finset.univ
    exact ⟨D,hD,fun x hx i ↦ hp x hx i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hu : C.U ∈ C.family := by
      refine ⟨Subset.rfl,C.base.2,C.time.upward C.visits.1 ?_
        (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
      exact fun t ht ↦ ⟨ht,(C.tube.1 (C.coords t ht).1).1⟩
    exact ⟨_,hu,fun _ _ i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨E,he,he'⟩ := h i
    obtain ⟨F,hf,hf'⟩ := ih
    refine ⟨_,C.complete_family.inter_mem he hf,fun x hx j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact he' x hx.1
    exact hf' x hx.2 j hj

#print axioms member_wall
#print axioms cleared_balls
#print axioms persistence_original
#print axioms common

end DefinableGradient.NormalChart.Width
