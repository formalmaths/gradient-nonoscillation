module

public import DefinableGradient.Observations
public import DefinableGradient.ExteriorOriginalChart
public import DefinableGradient.GraphWall
public import DefinableGradient.FrameSqrt

/-! # Corollary 8.2 (nri:clocks), entry into the definable chart on the chosen side -/

@[expose] public section
noncomputable section
open Set Matrix Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Formula Minimum OMinimal NormalChart FrameCalc

variable (C : Clock) {z : ℝ}
local notation "W" => chartDomain C.n (C.v z)
local notation "V" => chartV C.U (C.p z) (C.v z) (C.ε z)
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "φ" => phi (C.v z)
local notation "Q" => chartQ (C.v z)
local notation "j" => (fun w : Point C.n ↦ C.p z + phi (C.v z) w)

/-- Corollary 8.2 (nri:clocks). The two maps
of eq:obs-chart are definable. The norm, inverse and involution
formulas include the origin in the finite chart only. -/
theorem field_chart (hz : z ∈ C.Z) :
    C.S.DefMap W φ ∧ C.S.DefMatrix W Q ∧ MapsTo φ W W ∧
    ∀ w ∈ W, ‖φ w‖ = ‖w‖ ^ C.v z ∧ φ (φ w) = w ∧ Q w * Q w = 1 := by
  rcases (C.parameters z hz).1 with hv | hv
  · have hW : C.S.DefSet W := by
      have he : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [chartDomain,hv,he,Set.compl_def] using
        C.S.complement (C.S.defSingleton (0 : Point C.n))
    have hn (w) (hw : w ∈ W) : w ≠ 0 := hw.resolve_left (by rw [hv]; norm_num)
    have hφ (w) (_ : w ∈ W) : φ w = ‖w‖ ^ (-2 : ℝ) • w := by
      rw [phi,hv,show (-1 : ℝ) - 1 = -2 by norm_num]
    have hQ (w) (_ : w ∈ W) :
        Q w = 1 - (2 * ‖w‖ ^ (-2 : ℝ)) • Matrix.vecMulVec w.ofLp w.ofLp := by
      rw [chartQ,hv,show (-1 : ℝ) - 1 = -2 by norm_num,neg_mul,neg_smul,sub_eq_add_neg]
    have hd := Exterior.inversion_def hW hn hφ
    refine ⟨hd,Exterior.reflection_def hd hφ hQ,?_,?_⟩
    · intro w hw
      exact Or.inr (smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn w hw)) _).ne'
        (hn w hw))
    · intro w hw
      obtain ⟨hne,he⟩ := euclideanChart_inverse (hn w hw) (C.parameters z hz).1
      rw [zero_add,euclideanChart_off _ hne,sub_zero,euclideanChart_off _ (hn w hw),
        sub_zero] at he
      refine ⟨?_,he,(reflection_identities (hn w hw) _ (hQ w hw)).2.1⟩
      have h := euclideanChart_inv_norm (hn w hw)
      rw [euclideanChart_off _ (hn w hw),sub_zero] at h
      rw [phi,hv,Real.rpow_neg_one]
      exact h
  · have hW : C.S.DefSet W := by simpa [chartDomain,hv,Test] using Test.true_test C.S C.n
    have hφ : (φ : Point C.n → Point C.n) = id := by funext w; simp [phi,hv]
    have hQ : (Q : Point C.n → Mat C.n) = fun _ ↦ 1 := by funext w; simp [chartQ,hv]
    rw [hφ,hQ]
    refine ⟨?_,MDef.const C.n.pos hW (1 : Mat C.n),mapsTo_id _,?_⟩
    · apply map_of_test
      have hx := first C.n.val C.n.val
      exact (hx.mem (Nat.add_pos_left C.n.pos _) C.n.pos hW).conj ((second _ _).eq hx C.S)
    · intro w _
      simp [hv]

#print axioms field_chart

/-- Corollary 8.2 (nri:clocks). Restrict the
translated chart to its open ball and to points mapping into U.
Projecting its graph gives V and D. -/
theorem field_domain (hz : z ∈ C.Z) :
    C.S.DefMap V j ∧ C.S.DefSet V ∧ C.S.DefSet D := by
  have hd := (field_chart C hz).1
  have hB := C.S.defBall (n := C.n) 0 (C.parameters z hz).2.2.2.1
  have h : C.S.DefMap V j := by
    have hn := Nat.add_pos_left C.n.pos C.n.val
    have hx := first C.n.val C.n.val
    have hy := second C.n.val C.n.val
    have hp : Tuple (fun _ : Point (C.n.val + C.n.val) ↦ C.p z) := fun _ ↦ Formula.const _
    apply map_of_test
    apply iff_test ((graph hd hn C.n.pos hx (hy.sub hp)).conj
      ((hx.mem hn C.n.pos hB).conj (hy.mem hn C.n.pos C.hU.2)))
    intro t
    rw [sub_eq_iff_eq_add']
    constructor
    · rintro ⟨⟨hw,he⟩,hb,hu⟩
      exact ⟨⟨⟨hw,hb⟩,he ▸ hu⟩,he⟩
    · rintro ⟨⟨⟨hw,hb⟩,hu⟩,he⟩
      exact ⟨⟨hw,he⟩,hb,he.symm ▸ hu⟩
  exact ⟨h,C.S.domain h,LowerGraph.image_def C.n.pos C.n.pos h⟩

#print axioms field_domain

/-- Corollary 8.2(iv) (nri:clocks). Once the
chart norm is less than ε and the chart is admissible, applying φ
twice exhibits the original point as an element of D. -/
theorem entry (hz : z ∈ C.Z)
    (hterm : EndZero (oriented C.I z) (fun t ↦ ‖turn C.θ z t - C.p z‖ ^ C.v z)) :
    ∃ b ∈ oriented C.I z, turn C.θ z '' (oriented C.I z ∩ Ioi b) ⊆ D := by
  obtain ⟨_,hT,_,hε,_⟩ := C.parameters z hz
  obtain ⟨a,ha,h⟩ := hterm _ hε
  obtain ⟨_,_,hm,hi⟩ := field_chart C hz
  refine ⟨max a (C.T z),?_,?_⟩
  · rcases max_choice a (C.T z) with he | he
    · rwa [he]
    · rwa [he]
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  obtain ⟨hta,htT⟩ := max_lt_iff.mp ht'
  have hu : turn C.θ z t ∈ C.U := by
    obtain ⟨r,hr,rfl⟩ := ht
    apply C.hθ.1
    rcases C.hZ.2 z hz with he | he <;> simpa [he] using interior_subset hr
  let w := turn C.θ z t - C.p z
  have hw : w ∈ W := C.admissible z hz t ⟨ht,htT⟩
  have he : C.p z + φ (φ w) = turn C.θ z t := by rw [(hi w hw).2.1,add_sub_cancel]
  refine ⟨φ w,⟨⟨hm hw,?_⟩,he.symm ▸ hu⟩,he⟩
  rw [Metric.mem_ball,dist_zero_right,(hi w hw).1]
  exact h t ⟨ht,hta⟩

#print axioms entry

end DefinableGradient.Observations.Clock
