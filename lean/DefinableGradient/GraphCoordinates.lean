module

public import DefinableGradient.GraphWall

/-! # The normal displacement of a rotated Lipschitz graph -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Formula Minimum OMinimal Time
namespace LowerGraph
variable {S : OMinimal} {j k d : ℕ} {m q : ℕ+}

variable (R : Point (j + q.val) ≃ₗᵢ[ℝ] Point (j + q.val))
  {h : Point j → Point q} {Z : Point (j + q.val) → Point q}

theorem coords (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u)
    (x : Point (j + q.val)) :
    Z x = last j q.val (R x) - h (fstCoord j q.val (R x)) := by
  apply hz
  refine ⟨rfl, ?_⟩
  intro i l hil
  rw [split_coords, Fin.ext hil]

/-- Lemma 2.43 (lem:graph-lower), defined even for j = 0, since we test
the entire graph of h in positive dimension. -/
theorem displacement_def (hh : S.DefMap univ h)
    (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u) :
    S.DefMap univ Z := by
  let d := j + q.val
  have hd := Nat.add_pos_right j q.pos
  have hx := (first d q.val).rotate R
  have hf : Tuple (fun t ↦ fstCoord j q.val (R (fstCoord d q.val t))) :=
    fun i ↦ hx (i.castAdd q.val)
  have hl : Tuple (fun t ↦ last j q.val (R (fstCoord d q.val t))) :=
    fun i ↦ hx (i.natAdd j)
  apply map_of_test
  apply iff_test ((hf.cat (hl.sub (second _ _))).mem (Nat.add_pos_left hd q.val) hd hh)
  intro w
  rw [coords R hz, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨v, _, he⟩
    have hv := congrArg (fstCoord j q.val) he
    have hl' := congrArg (last j q.val) he
    simp only [fstCoord_concat] at hv
    simp only [last_concat] at hl'
    subst v
    rw [hl', sub_sub_cancel]
  · intro he
    exact ⟨_, mem_univ _, by rw [he, sub_sub_cancel]⟩

theorem compose {E : Set (Point m)} {γ : Point m → Point d}
    (hd : 0 < d) (hg : S.DefMap E γ) {f : Point d → Point q} (hf : S.DefMap univ f) :
    S.DefMap E (f ∘ γ) := by
  let k := m.val + q.val
  have hk : 0 < k := Nat.add_pos_left m.pos _
  have hl := Nat.add_pos_left hk d
  let P := fun (t : Point k) x ↦ (fstCoord m.val q.val t ∈ E ∧ x = γ (fstCoord m.val q.val t)) ∧
    (x ∈ univ ∧ last m.val q.val t = f x)
  have h : Test S (fun t ↦ ∃ x, P t x) :=
    exists_point hk hd (P := P)
      ((graph hg hl m.pos ((first _ _).lift d) (second _ _)).conj
       (graph hf hl hd (second _ _) ((second _ _).lift d)))
  apply map_of_test
  apply iff_test h
  intro t
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, _, he⟩
    exact ⟨hx, he⟩
  · exact fun h' ↦ ⟨_, ⟨h'.1, rfl⟩, mem_univ _, h'.2⟩

theorem pieces (x y : Point (j + q.val)) :
    ‖fstCoord j q.val x - fstCoord j q.val y‖ ≤ ‖x - y‖ ∧
    ‖last j q.val x - last j q.val y‖ ≤ ‖x - y‖ := by
  have he := Fourth.norm_cat (fstCoord j q.val x - fstCoord j q.val y)
    (last j q.val x - last j q.val y)
  rw [← Fourth.cat_sub, split_coords, split_coords] at he
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm

/-- Lemma 2.43 (lem:graph-lower), Lipschitz constant for Z. -/
theorem displacement_lip {L : ℝ≥0} (hl : LipschitzWith L h)
    (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u)
    (x y : Point (j + q.val)) : ‖Z x - Z y‖ ≤ (1 + (L : ℝ)) * ‖x - y‖ := by
  have hp := pieces (q := q) (j := j) (R x) (R y)
  rw [← map_sub, R.norm_map] at hp
  have h' := hl.dist_le_mul (fstCoord j q.val (R x)) (fstCoord j q.val (R y))
  rw [dist_eq_norm, dist_eq_norm] at h'
  rw [coords R hz, coords R hz, sub_sub_sub_comm, add_mul, one_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add hp.2 (h'.trans (mul_le_mul_of_nonneg_left hp.1 L.coe_nonneg)))

/-- Lemma 2.43 (lem:graph-lower), eq:graph-distance multiplied by K.
Use the graph point over the same base coordinate. -/
theorem graph_distance {T : Point (j + q.val) → Point m} {K : ℝ≥0} (hk : LipschitzWith K T)
    (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u)
    (x : Point (j + q.val)) :
    Metric.infDist (T x) (closure (range (fun u ↦ T (R.symm (concatenate u (h u)))))) ≤
      K * ‖Z x‖ := by
  let u := fstCoord j q.val (R x)
  let v := last j q.val (R x)
  let z := R.symm (concatenate u (h u))
  have he : dist x z = ‖Z x‖ := by
    rw [← R.isometry.dist_eq x z, dist_eq_norm, coords R hz]
    have he' : R x - R z = concatenate (u - u) (v - h u) := by
      rw [← Fourth.cat_sub, show concatenate u v = R x from split_coords _]
      simp [z]
    rw [he', ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine le_trans (Metric.infDist_le_dist_of_mem (subset_closure
    (show T z ∈ range (fun u ↦ T (R.symm (concatenate u (h u)))) from ⟨u, rfl⟩))) ?_
  rw [← he]
  exact hk.dist_le_mul x z

#print axioms displacement_def
#print axioms displacement_lip
#print axioms graph_distance
end LowerGraph
end DefinableGradient
