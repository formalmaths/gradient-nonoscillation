module

public import DefinableGradient.ClearanceWidth

/-! # The scalar observation contradiction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Width
open OMinimal Formula Minimum FrameWeighted

variable (C : Width) {E : Set (Point C.m)} {f : Point C.m → ℝ}
  {b : Point C.m} {ε : ℝ}

/-- Lemma 3.8(iv) (lem:clearance, eq:clear-contradiction). Intersect the
two persistent tests with the width estimate at unit radius. -/
theorem observation_contradiction (he : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hbd : Bornology.IsBounded (f '' E)) (hd : C.S.DefScalar E f)
    (hb : ‖b‖ = 1) (hε : 0 < ε)
    (hbad : {z ∈ E | ε ≤ C.a z * D f b z} ∈ C.family) :
    ∃ V ∈ C.family, ∀ y ∈ V, Metric.closedBall y (C.a y) ⊆ E ∧
      ε/2 ≤ f (y + C.a y • b) - f y ∧ f (y + C.a y • b) - f y ≤ ε/4 := by
  obtain ⟨p,hp⟩ := C.scalar_limit he hbd hd
  have hm := C.complete_family.inter_mem hbad (hp ε hε)
  obtain ⟨A,ha,ha'⟩ := C.persistence_original 1 one_pos _ hm
  obtain ⟨B,hB,hB'⟩ := C.width_control one_pos one_pos
  simp only [one_mul] at ha' hB'
  refine ⟨_,C.complete_family.inter_mem ha hB,?_⟩
  rintro y ⟨hy,hby⟩
  change Point C.m at y
  have hw := C.width.2.1 y (ha.1 hy)
  have hs : Metric.closedBall y (C.a y) ⊆ E := fun _ hz ↦ (ha' y hy hz).1.1
  obtain ⟨hx,z,hz,hmean⟩ := ball_mean ho hf hb hw hs
  refine ⟨hs,?_,?_⟩
  · have h₁ := (ha' y hy hz).1.2
    have h₂ := (abs_le.mp (hB' y hby z hz).2.1).2
    have h₃ := C.width.2.1 z (he.1 (hs hz))
    have h₄ : 0 < D f b z := pos_of_mul_pos_right (hε.trans_le h₁) h₃.le
    have h₅ := mul_le_mul_of_nonneg_right (show C.a z ≤ 2*C.a y by linarith) h₄.le
    linarith
  · have h₁ := (abs_lt.mp (ha' y hy hx).2.2).2
    have h₂ := (abs_lt.mp (ha' y hy (Metric.mem_closedBall_self hw.le)).2.2).1
    linarith

/-- Lemma 3.8(iv) (lem:clearance), the definable signed weighted test on E.
Completeness excludes the large side by the two incompatible secant estimates. -/
theorem small_signed (he : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hbd : Bornology.IsBounded (f '' E)) (hd : C.S.DefScalar E f)
    (hb : ‖b‖ = 1) (hε : 0 < ε) :
    C.U \ {z ∈ E | ε ≤ C.a z * D f b z} ∈ C.family := by
  have hD := D_def C.positiveDim ho hd hf.differentiableOn_one b
  have ha : C.S.DefScalar E C.a :=
    C.S.defMap_subset C.positiveDim one_pos C.width.2.2 he.2.1 he.1
  let A := {z ∈ E | ε ≤ C.a z * D f b z}
  have ht : C.S.DefSet A := by
    let a := second C.m 2 0
    let d := second C.m 2 1
    have h := exists_point C.positiveDim (by decide : 0 < 2) (P := fun z v ↦
      (z ∈ E ∧ v 0 = C.a z) ∧ (z ∈ E ∧ v 1 = D f b z) ∧ ε ≤ v 0 * v 1)
      ((ScalarCounts.value_test (Nat.add_pos_left C.positiveDim _) ha (first _ _) a).conj
        ((ScalarCounts.value_test (Nat.add_pos_left C.positiveDim _) hD (first _ _) d).conj
          ((Formula.const ε).le (a.mul d) C.S)))
    apply iff_test h
    intro z
    constructor
    · rintro ⟨v,⟨hz,h₁⟩,⟨_,h₂⟩,h₃⟩
      exact ⟨hz,by rwa [h₁,h₂] at h₃⟩
    · rintro ⟨hz,hz'⟩
      exact ⟨WithLp.toLp 2 ![C.a z,D f b z],⟨hz,rfl⟩,⟨hz,rfl⟩,hz'⟩
  apply (C.complete_family.choice A (fun _ hz ↦ he.1 hz.1) ht).resolve_left
  intro hbad
  obtain ⟨V,hv,h⟩ := C.observation_contradiction he ho hf hbd hd hb hε hbad
  obtain ⟨y,hy⟩ := C.complete_family.member_nonempty hv
  have := (h y hy).2.1.trans (h y hy).2.2
  linarith

/-- Lemma 3.8(iv) (lem:clearance), apply the scalar estimate to both unit directions. -/
theorem small_entry (he : E ∈ C.family) (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hbd : Bornology.IsBounded (f '' E)) (hd : C.S.DefScalar E f)
    (hb : ‖b‖ = 1) (hε : 0 < ε) :
    ∃ V ∈ C.family, ∀ z ∈ V, z ∈ E ∧ |C.a z * D f b z| ≤ ε := by
  have hp := C.small_signed he ho hf hbd hd hb hε
  have hn := C.small_signed he ho hf hbd hd (show ‖-b‖ = 1 by rwa [norm_neg]) hε
  refine ⟨_,C.complete_family.inter_mem he (C.complete_family.inter_mem hp hn),?_⟩
  rintro z ⟨hz,⟨_,h₁⟩,_,h₂⟩
  have hu : C.a z * D f b z < ε := lt_of_not_ge (fun h ↦ h₁ ⟨hz,h⟩)
  have hl : C.a z * D f (-b) z < ε := lt_of_not_ge (fun h ↦ h₂ ⟨hz,h⟩)
  rw [D,map_neg,mul_neg,neg_lt] at hl
  exact ⟨hz,abs_le.mpr ⟨hl.le,hu.le⟩⟩

#print axioms observation_contradiction
#print axioms small_signed
#print axioms small_entry

end DefinableGradient.NormalChart.Width
