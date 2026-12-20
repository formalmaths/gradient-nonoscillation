module

public import DefinableGradient.ClockEnergyFlow
public import DefinableGradient.ObservationOriginal
public import DefinableGradient.AmbientMetric

/-! # Corollary 8.5 (nri:variation), the oriented flow and sign partition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Formula OMinimal Minimum Blocks

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)

/-- Corollary 8.5 (nri:variation). The oriented
chain rule of Corollary 8.2, followed by division by the positive
trace, gives the nonnegative rate α multiplying zY on zJ. -/
theorem variation_flow (hz : z ∈ C.Z) :
    let α := fun r ↦ C.rate (z * r) * (C.M (x r)).trace⁻¹
    LocAC x O ∧ (∀ r ∈ O, 0 ≤ α r) ∧
    (∀ᵐ r : ℝ, r ∈ O → HasDerivAt x (α r • z • C.Y (x r)) r) := by
  intro α
  have ht (r) (hr : r ∈ O) : 0 < (C.M (x r)).trace :=
    (C.hM.2 _ (C.turn_maps hz hr)).2.trace_pos
  refine ⟨C.turn_ac hz,?_,?_⟩
  · intro r hr
    have hi : z * r ∈ interior C.I := by
      rw [C.oriented_eq hz] at hr
      exact hr
    exact mul_nonneg (C.hrate.1 _ hi) (inv_nonneg.mpr (ht _ hr).le)
  · filter_upwards [(C.turn_flow hz).2] with r hr
    intro h
    rw [(C.fields.2.2 _ (C.turn_maps hz h)).2, smul_comm z, smul_smul]
    unfold α
    rw [mul_assoc, inv_mul_cancel₀ (ht _ h).ne', mul_one, smul_smul]
    exact hr h

#print axioms variation_flow

/-- Corollary 8.5 (nri:variation). Restrict the
observation and oriented field to Ω ∩ D. Apply Lemma 8.4(i)–(ii)
to the resulting flow without requiring definability of the path. -/
theorem variation_partition (hz : z ∈ C.Z) {q : ℕ+} {Ω : Set (Point C.n)}
    (hd : C.S.DefSet Ω) {f : Point C.n → Point q} (hf : C.S.DefMap Ω f)
    (hD : C.S.DefSet D) (hY : C.S.DefMap D C.Y) :
    ∃ 𝓐 ∈ Blocks.Part (univ : Set (Point C.n)), 𝓐.Finite ∧
      (∀ A ∈ 𝓐, C.S.DefSet A) ∧
      ∀ A ∈ 𝓐, ∀ K ⊆ O ∩ x ⁻¹' (Ω ∩ D), Convex ℝ K →
        x '' K ⊆ A → SignedMonotone (f ∘ x) K := by
  let Γ := Ω ∩ D
  have hn := C.n.pos
  have hΓ : C.S.DefSet Γ := Test.conj (P := (· ∈ Ω)) (Q := (· ∈ D)) hd hD
  have hf' := C.S.defMap_subset hn q.pos hf hΓ inter_subset_left
  have hY' := C.S.defMap_subset hn hn hY hΓ inter_subset_right
  have hV : C.S.DefMap Γ (fun w ↦ z • C.Y w) := by
    apply map_of_test
    have hy : Tuple (fun t ↦ z • last C.n.val C.n.val t) :=
      fun i ↦ (Formula.const z).mul (second C.n.val C.n.val i)
    apply iff_test (graph hY' (Nat.add_pos_left hn _) hn (first _ _) hy)
    intro t
    rcases C.hZ.2 z hz with he | he
    · simp only [he, neg_one_smul, neg_eq_iff_eq_neg]
    · simp only [he, one_smul]
  have ho : IsOpen O := by
    rw [C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hne : (interior O).Nonempty := by
    rw [ho.interior_eq]
    exact ⟨_,(C.parameters z hz).2.1⟩
  obtain ⟨hac,hα,hflow⟩ := variation_flow C hz
  obtain ⟨𝓐,hp,hfin,hdef,hpiece,_⟩ := observation_pieces_original C.S C.n q Γ hΓ
    f _ hf' hV O (C.oriented_convex hz) hne x hac _ hα
    (hflow.mono fun _ h hr _ ↦ h (interior_subset hr))
  exact ⟨𝓐,hp,hfin,hdef,hpiece⟩

#print axioms variation_partition

end DefinableGradient.Observations
