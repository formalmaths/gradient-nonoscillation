module

public import DefinableGradient.ClockFieldDirection
public import DefinableGradient.GradientDef

/-! # Corollary 8.2 (nri:clocks), definability of the field and eventual entry -/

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

/-- Corollary 8.2(iii) (nri:clocks). Project the graph
determined by eq:obs-direction over the punctured chart. At the center,
intersect the single graph point with the condition that it belongs to D. -/
theorem field_def (hz : z ∈ C.Z) : C.S.DefMap D C.Y := by
  let n := C.n.val
  have hn : 0 < n := C.n.pos
  let x := fstCoord n n
  let y := last n n
  let R := fun w : Point C.n ↦ -(C.N z w).trace • (Q w * (C.N z w)⁻¹ * Q w)
  have hR : MDef C.S V R := field_matrix C hz
  have hact (w : Point C.n) (hw : w ∈ V \ {0}) :
      C.Y (j w) = Matrix.toEuclideanLin (R w) (gradient C.F (j w)) := by
    rw [field_identity C hz hw]
    simp only [R, map_smul, LinearMap.smul_apply]
  obtain ⟨hdj,_,hD⟩ := field_domain C hz
  have hg := gradient_def C.S C.hU.1 C.hF.1 C.hF.2
  have hx : Tuple x := first n n
  have hy : Tuple y := second n n
  have hn₂ := Nat.add_pos_left hn n
  have hn₃ := Nat.add_pos_left hn₂ n
  have hn₄ := Nat.add_pos_left hn₃ n
  have hmain : Test C.S (fun t ↦ ∃ w : Point n, (w ∈ V ∧ x t = j w) ∧ w ≠ 0 ∧
      ∃ u : Point n, (x t ∈ C.U ∧ u = gradient C.F (x t)) ∧
      ∃ m : Point (n*n), (w ∈ V ∧ m = flatten (R w)) ∧
        y t = toEuclideanLin (unflat n n m) u) := by
    apply exists_point hn₂ hn
    have hw := second (n+n) n
    apply Test.conj (graph hdj hn₃ hn hw (hx.lift n))
    apply Test.conj ((hw.mem hn₃ hn (C.S.defSingleton 0)).neg)
    apply exists_point hn₃ hn
    have hu := second (n+n+n) n
    apply Test.conj (graph hg hn₄ hn ((hx.lift n).lift n) hu)
    apply exists_point hn₄ (Nat.mul_pos hn hn)
    have hm := second (n+n+n+n) (n*n)
    apply Test.conj (graph hR (Nat.add_pos_left hn₄ _) hn ((hw.lift n).lift (n*n)) hm)
    exact (((hy.lift n).lift n).lift (n*n)).eq
      (action_terms (a := n) (b := n) hm (hu.lift _)) C.S
  have hcenter : Test C.S (fun t ↦ x t ∈ D ∧ x t = C.p z ∧ y t = C.Y (C.p z)) := by
    apply Test.conj (hx.mem hn₂ hn hD)
    exact (hx.eq (w := fun _ ↦ C.p z) (fun _ ↦ Formula.const _) C.S).conj
      (hy.eq (w := fun _ ↦ C.Y (C.p z)) (fun _ ↦ Formula.const _) C.S)
  apply map_of_test
  apply iff_test (hmain.disj hcenter)
  intro t
  change _ ↔ x t ∈ D ∧ y t = C.Y (x t)
  constructor
  · rintro (⟨w,⟨hw,he⟩,hnw,_,⟨_,rfl⟩,_,⟨_,rfl⟩,hy⟩ | ⟨hx,he,hy⟩)
    · rw [unflat_flatten,he,← hact w ⟨hw,hnw⟩] at hy
      exact ⟨⟨w,hw,he.symm⟩,hy.trans (congrArg C.Y he.symm)⟩
    · exact ⟨hx,hy.trans (congrArg C.Y he.symm)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨w,hw,he⟩ := hx
    change j w = x t at he
    by_cases hwz : w = 0
    · have hp : x t = C.p z := by rw [← he,hwz]; simp [phi]
      exact Or.inr ⟨⟨w,hw,he⟩,hp,hy.trans (congrArg C.Y hp)⟩
    · refine Or.inl ⟨w,⟨hw,he.symm⟩,hwz,_,⟨he ▸ hw.2,rfl⟩,_,⟨hw,rfl⟩,?_⟩
      rw [unflat_flatten,hy,← he,hact w ⟨hw,hwz⟩]

#print axioms field_def

/-- Corollary 8.2(iii)–(iv) (nri:clocks). Given (i), the chart image
and restricted field are definable and the oriented trajectory eventually
remains in the chart image. -/
theorem field_entry (hz : z ∈ C.Z)
    (hterm : EndZero (oriented C.I z) (fun t ↦ ‖turn C.θ z t - C.p z‖ ^ C.v z)) :
    (C.S.DefSet D ∧ C.S.DefMap D C.Y) ∧
    (∃ b ∈ oriented C.I z, turn C.θ z '' (oriented C.I z ∩ Ioi b) ⊆ D) :=
  ⟨⟨(field_domain C hz).2.2,field_def C hz⟩,entry C hz hterm⟩

#print axioms field_entry

end DefinableGradient.Observations.Clock
