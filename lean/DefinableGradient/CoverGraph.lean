module

public import DefinableGradient.GraphCoordinates

/-! # A piece with a Lipschitz inverse projection is a Lipschitz graph -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Formula OMinimal

/-- Lemma 2.37 (pre:cover), graph of the height function on the projection.
The equality of sets gives definability directly, even for base dimension zero. -/
theorem piece_graph {S : OMinimal} {j : ℕ} {q : ℕ+} {E : Set (Point (j + q.val))}
    (hd : S.DefSet E) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ C * ‖fstCoord j q.val x - fstCoord j q.val y‖) :
    let D := fstCoord j q.val '' E
    S.DefSet D ∧ ∃ g : Point j → Point q, S.DefMap D g ∧
      LipschitzOnWith ⟨C, hC⟩ g D ∧ (fun u ↦ concatenate u (g u)) '' D = E := by
  intro D
  let π := fstCoord j q.val
  have hi : InjOn π E := by
    intro x hx y hy hxy
    have h : ‖x - y‖ ≤ C * ‖π x - π y‖ := hl x hx y hy
    rw [hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let f := Function.invFunOn π E
  have hi' : LeftInvOn f π E := hi.leftInvOn_invFunOn
  let g := last j q.val ∘ f
  have hg : (fun u ↦ concatenate u (g u)) '' D = E := by
    have he (x) (hx : x ∈ E) : concatenate (π x) (g (π x)) = x := by
      rw [show g (π x) = last j q.val x from congrArg (last j q.val) (hi' hx)]
      exact split_coords x
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change concatenate (π y) (g (π y)) ∈ E
      rwa [he y hy]
    · intro hx
      exact ⟨_, mem_image_of_mem π hx, he x hx⟩
  have hlip : LipschitzOnWith ⟨C,hC⟩ g D := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (last j q.val (f (π x))) (last j q.val (f (π y))) ≤ C * dist (π x) (π y)
    rw [hi' hx, hi' hy, dist_eq_norm, dist_eq_norm]
    exact (LowerGraph.pieces (j := j) (q := q) x y).2.trans (hl x hx y hy)
  exact ⟨S.project hd, g, by unfold DefMap; rwa [hg], hlip, hg⟩

#print axioms piece_graph

/-- Lemma 2.37 (pre:cover), use Lemma 2.35 on the nonempty projection
and retain every point of the piece in the resulting global graph. -/
theorem extend_direct {S : OMinimal} {j : ℕ} {q : ℕ+} {E : Set (Point (j + q.val))}
    (hd : S.DefSet E) (hne : E.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ C * ‖fstCoord j q.val x - fstCoord j q.val y‖) :
    ∃ H : Point j → Point q, S.DefMap univ H ∧ (∃ K, LipschitzWith K H) ∧
      ∀ x ∈ E, ∃ u, SplitCoords x u (H u) := by
  obtain ⟨hd', g, hg, hlip, he⟩ := piece_graph (j := j) (q := q) hd hC hl
  obtain ⟨H, hH, hL, hEq⟩ := Extension.graph_extension S j q _
    (hne.image (fstCoord j q.val)) hd' g hg ⟨_, hlip⟩
  refine ⟨H, hH, hL, ?_⟩
  intro x hx
  rw [← he] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨u, rfl, ?_⟩
  intro i l hil
  rw [hEq hu, Fin.ext hil]

#print axioms extend_direct

/-- Lemma 2.37 (pre:cover), the graph extension with the exact coordinate
and dimension conventions of GraphCoverStatement. -/
theorem extend_piece {S : OMinimal} {n j : ℕ} (hj : j < n) {E : Set (Point n)}
    (hd : S.DefSet E) (hne : E.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ x ∈ E, ∀ y ∈ E,
      ‖x - y‖ ≤ C * ‖toLp 2 (fun i : Fin j ↦ (x - y) (i.castLE hj.le))‖) :
    ∃ H : Point j → Point (n - j), S.DefMap univ H ∧ (∃ K, LipschitzWith K H) ∧
      ∀ x ∈ E, ∃ u, SplitCoords x u (H u) := by
  suffices h : ∀ q : ℕ+, n = j + q.val →
      ∃ H : Point j → Point q, S.DefMap univ H ∧ (∃ K, LipschitzWith K H) ∧
        ∀ x ∈ E, ∃ u, SplitCoords x u (H u) from
    h ⟨n - j, Nat.sub_pos_of_lt hj⟩ (Nat.add_sub_of_le hj.le).symm
  rintro q rfl
  exact extend_direct (j := j) (q := q) hd hne hC hl

#print axioms extend_piece

end DefinableGradient.Cover

