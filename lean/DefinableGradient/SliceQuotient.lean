module

public import DefinableGradient.SliceLimit

/-!
# Limits of the graph quotients in Lemma 2.44

Each rotated graph gives a bounded definable difference quotient away
from its graph. Apply Lemma 2.32 to the base on this late domain.
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Formula Minimum OMinimal Time

/-- Lemma 2.44 (eq:graph-quotient), the distance to the chosen point
on the rotated graph is the absolute scalar displacement. -/
theorem slice_dist {j : ℕ} (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1))
    (η : Point j → Point 1) (z : Point (j + 1)) :
    dist z (U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))) =
      |(last j 1 (U z) - η (fstCoord j 1 (U z))) 0| := by
  let x := fstCoord j 1 (U z)
  let y := last j 1 (U z)
  let u := U.symm (concatenate x (η x))
  have he : U z - U u = concatenate (x - x) (y - η x) := by
    rw [← Fourth.cat_sub, show concatenate x y = U z from split_coords _]
    simp [u]
  change dist z u = |(y - η x) 0|
  rw [← U.isometry.dist_eq z u, dist_eq_norm, he, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    Fourth.norm_cat, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]

#print axioms slice_dist

namespace SliceLimit
variable {S : OMinimal} {j m k : ℕ} {n : ℕ+}

/-- Lemma 2.44 (eq:graph-quotient), definable projection
along the last rotated coordinate onto the prescribed graph. The graph
membership test is in dimension j+1, so it also covers j = 0. -/
theorem graph_point_def (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1))
    {η : Point j → Point 1} (hη : S.DefMap univ η) :
    S.DefMap univ (fun z ↦ U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))) := by
  let d := j + 1
  have hd : 0 < d := Nat.succ_pos _
  have hx := (first d d).rotate U
  have hy := (second d d).rotate U
  have hfst : Tuple (fun z ↦ fstCoord j 1 (U (fstCoord d d z))) :=
    fun i ↦ hx (i.castAdd 1)
  have hsnd : Tuple (fun z ↦ fstCoord j 1 (U (last d d z))) :=
    fun i ↦ hy (i.castAdd 1)
  apply map_of_test
  apply iff_test ((hfst.eq hsnd S).conj (hy.mem (Nat.add_pos_left hd _) hd hη))
  intro z
  constructor
  · rintro ⟨he, v, _, hv⟩
    dsimp only at hv
    have hxv := he.trans (congrArg (fstCoord j 1) hv.symm)
    rw [fstCoord_concat] at hxv
    exact ⟨mem_univ _, by rw [hxv, hv, U.symm_apply_apply]⟩
  · rintro ⟨_, hy'⟩
    rw [hy', U.apply_symm_apply, fstCoord_concat]
    exact ⟨rfl, _, mem_univ _, rfl⟩

/-- Lemma 2.44 (eq:graph-quotient), test the complement of the graph
by the nonvanishing of the scalar displacement. -/
theorem nonzero_def (hm : 0 < m) {e : Point m → Point 1} (he : S.DefMap univ e) :
    S.DefSet {x | e x 0 ≠ 0} := by
  have h := graph he hm hm (Formula.identity m) (Formula.const 0).single
  apply iff_test (Q := fun x ↦ e x 0 ≠ 0) h.neg
  intro x
  rw [and_iff_right (mem_univ _)]
  apply not_congr
  exact ⟨fun hv ↦ congrArg (fun u : Point 1 ↦ u 0) hv.symm,
    fun hv ↦ PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hv.symm⟩

/-- Lemma 2.44 (eq:graph-quotient), polynomial test for the difference
quotient with a free scalar and a free vector for the subtracted value. -/
theorem quotient_def (hm : 0 < m) {e : Point m → Point 1} (he : S.DefMap univ e)
    {h v : Point m → Point n} (hh : S.DefMap univ h) (hv : S.DefMap univ v) :
    S.DefMap {x | e x 0 ≠ 0} (fun x ↦ (e x 0)⁻¹ • (h x - v x)) := by
  let d := m + n.val
  have hd : 0 < d := Nat.add_pos_left hm _
  have ht : Test S (fun z : Point d ↦ ∃ c : Point 1,
      (fstCoord m n.val z ∈ univ ∧ c = e (fstCoord m n.val z)) ∧ c 0 ≠ 0 ∧
      ∃ w : Point n, (fstCoord m n.val z ∈ univ ∧ w = v (fstCoord m n.val z)) ∧
        (fstCoord m n.val z ∈ univ ∧
          c 0 • last m n.val z + w = h (fstCoord m n.val z))) := by
    apply exists_point hd one_pos
    have hx := (first m n.val).lift 1
    apply Test.conj (graph he (Nat.succ_pos _) hm hx (second d 1))
    apply Test.conj ((second d 1 0).eq (Formula.const 0) S).neg
    apply exists_point (Nat.succ_pos _) n.pos
    have hd' := Nat.add_pos_right (d + 1) n.pos
    apply Test.conj (graph hv hd' hm (hx.lift _) (second _ _))
    apply graph hh hd' hm (hx.lift _)
    intro i
    exact (((second d 1 0).lift n.val).mul (((second m n.val i).lift 1).lift n.val)).add
      (second (d + 1) n.val i)
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, hc, _, ⟨_, rfl⟩, _, hw⟩
    refine ⟨hc, ?_⟩
    rw [← hw, add_sub_cancel_right, inv_smul_smul₀ hc]
  · rintro ⟨hc, hw⟩
    refine ⟨_, ⟨mem_univ _, rfl⟩, hc, _, ⟨mem_univ _, rfl⟩, mem_univ _, ?_⟩
    change e (fstCoord m n.val z) 0 ≠ 0 at hc
    rw [hw, smul_inv_smul₀ hc, sub_add_cancel]

#print axioms graph_point_def
#print axioms nonzero_def
#print axioms quotient_def

end SliceLimit

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-quotient. On the late
complement of the rotated graph, the Lipschitz estimate bounds the quotient
by the Lipschitz constant, so Lemma 2.32 yields the claimed vector limit. -/
theorem slice_quotient {S : OMinimal} {j : ℕ} {n : ℕ+} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : IsTimeFilter J 𝓓) {b : ℝ → Point (j + 1)} (hb : CompleteOpenType S J 𝓓 J b)
    {h : Point (j + 1) → Point n} (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h)
    (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) {η : Point j → Point 1} (hη : S.DefMap univ η) :
    let e := fun z ↦ last j 1 (U z) - η (fstCoord j 1 (U z))
    let u := fun z ↦ U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))
    (∀ᶠ t in SliceLimit.along ht, e (b t) 0 ≠ 0) →
    ∃ c : Point n, Tendsto (fun t ↦ (e (b t) 0)⁻¹ • (h (b t) - h (u (b t))))
      (SliceLimit.along ht) (𝓝 c) := by
  intro e u hne
  have hj : 0 < j + 1 := Nat.succ_pos _
  have he : S.DefMap univ e := by
    apply LowerGraph.displacement_def (q := 1) U hη
    intro z a r hz
    have heq : U z = concatenate a r := PiLp.ext fun i ↦ hz.2 i i rfl
    simp only [e, heq]
    exact congrArg₂ (· - ·) (last_concat a (show Point 1 from r))
      (congrArg η (fstCoord_concat a (show Point 1 from r)))
  have hu : S.DefMap univ u := SliceLimit.graph_point_def U hη
  have hv : S.DefMap univ (h ∘ u) :=
    LowerGraph.compose (m := ⟨j + 1, hj⟩) (q := n) hj hu hh
  let T := {z | e z 0 ≠ 0}
  let g := fun z ↦ (e z 0)⁻¹ • (h z - h (u z))
  have hT : S.DefSet T := SliceLimit.nonzero_def hj he
  have hg : S.DefMap T g := SliceLimit.quotient_def (n := n) hj he hh hv
  obtain ⟨L, hL⟩ := hlip
  have hbd : Bornology.IsBounded (g '' T) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨L, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hdist : dist z (u z) = |e z 0| := slice_dist U η z
    have hle := hL.dist_le_mul z (u z)
    rw [hdist, dist_eq_norm] at hle
    change e z 0 ≠ 0 at hz
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hz), mul_comm]
    exact hle
  obtain ⟨c, hc⟩ := observation_limit S (j + 1) n J 𝓓 ht b hb T hT hne g hbd hg
  exact ⟨c, SliceLimit.limit ht hc⟩

#print axioms slice_quotient

end DefinableGradient
