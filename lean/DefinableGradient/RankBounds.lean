module

public import DefinableGradient.RankJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # The bounds for coordinate transfer in Proposition 2.52 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace RankAux
variable {𝓢 : OMinimal} {m d k q : ℕ} {U : Set (Point m)}

/-- Proposition 2.52 (nri:s2:blocks), restrict an everywhere-defined
definable map to the selected open base. -/
theorem restrict_def (hu : 𝓢.DefSet U) {f : Point m → Point d} (hf : 𝓢.DefMap univ f) :
    𝓢.DefMap U f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact point_def _ _ _
  have ha := Nat.add_pos_left hm d
  apply map_of_test
  apply iff_test (((first m d).mem ha hm hu).conj
    (graph hf ha hm (first m d) (second m d)))
  intro z
  rw [and_iff_right (mem_univ _)]

/-- Proposition 2.52 (nri:s2:blocks), the graph position is definable. -/
theorem position_def {h : Point m → Point k} {P : Point m → Point (m + k)}
    (hh : 𝓢.DefMap U h) (he : ∀ x, P x = concatenate x (h x)) : 𝓢.DefMap U P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact point_def _ _ _
  let a := m + k
  have ha := Nat.add_pos_left hm a
  have hx := first m a
  have hy := second m a
  have hv : Tuple (fun z ↦ fstCoord m k (last m a z)) := fun i ↦ hy (i.castAdd k)
  have hw : Tuple (fun z ↦ last m k (last m a z)) := fun i ↦ hy (i.natAdd m)
  apply map_of_test
  apply iff_test ((hv.eq hx 𝓢).conj (graph hh ha hm hx hw))
  intro z
  constructor
  · rintro ⟨hv', hu, hw'⟩
    refine ⟨hu, ?_⟩
    rw [he, ← hw', ← hv', split_coords]
  · rintro ⟨hu, hy'⟩
    rw [hy', he, fstCoord_concat, last_concat]
    exact ⟨rfl, hu, rfl⟩

/-- Proposition 2.52 (nri:s2:blocks), definable composition over the
base when every image point belongs to the outer domain. -/
theorem compose_def (hd : 0 < d) {P : Point m → Point d} (hp : 𝓢.DefMap U P)
    {V : Set (Point d)} {F : Point d → Point q} (hf : 𝓢.DefMap V F) (hmap : MapsTo P U V) :
    𝓢.DefMap U (F ∘ P) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact point_def _ _ _
  have ha := Nat.add_pos_left hm q
  have hb := Nat.add_pos_left ha d
  let Q := fun (z : Point (m + q)) (v : Point d) ↦
    (fstCoord m q z ∈ U ∧ v = P (fstCoord m q z)) ∧ v ∈ V ∧ last m q z = F v
  have ht : Test 𝓢 (fun z ↦ ∃ v, Q z v) :=
    exists_point ha hd (P := Q)
      ((graph hp hb hm ((first m q).lift d) (second _ _)).conj
        (graph hf hb hd (second _ _) ((second m q).lift d)))
  apply map_of_test
  apply iff_test ht
  intro z
  exact ⟨fun ⟨_, ⟨hu, rfl⟩, _, he⟩ ↦ ⟨hu, he⟩, fun h ↦ ⟨_, ⟨h.1, rfl⟩, hmap h.1, h.2⟩⟩

/-- Proposition 2.52 (nri:s2:blocks), the last coordinates of P inherit
its full smoothness order on U. -/
theorem regular_h {h : Point m → Point k} {P : Point m → Point (m + k)}
    (he : ∀ x, P x = concatenate x (h x)) {p : WithTop ℕ∞} (hp : ContDiffOn ℝ p P U) :
    ContDiffOn ℝ p h U := by
  apply contDiffOn_euclidean.mpr
  intro i
  apply (contDiffOn_euclidean.mp hp (i.natAdd m)).congr
  intro x _
  rw [he]
  exact (Fin.append_right _ _ i).symm

/-- Proposition 2.52 (eq:rank-bounds), the block column operation
is linear on the pair consisting of the Jacobian and the frame. -/
def juxtapose (m d k : ℕ) :
    (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin k) ℝ) →ₗ[ℝ]
      Matrix (Fin d) (Fin (m + k)) ℝ where
  toFun p := columns p.1 p.2
  map_add' := by
    intro x y
    ext i j
    cases j using Fin.addCases <;> simp [columns]
  map_smul' := by
    intro c x
    ext i j
    cases j using Fin.addCases <;> simp [columns]

/-- Proposition 2.52 (eq:rank-bounds), the block matrix has regularity
of order p from the order p+1 of P and order p of N. -/
theorem regular_columns {P : Point m → Point d} {N : Point m → Matrix (Fin d) (Fin k) ℝ}
    {p : ℕ} (ho : IsOpen U) (hp : ContDiffOn ℝ (p + 1 : ℕ) P U) (hn : ContDiffOn ℝ p N U) :
    ContDiffOn ℝ p (fun x ↦ columns (jacobian P x) (N x)) U := by
  let A : (Point m →L[ℝ] Point d) →L[ℝ] Matrix (Fin d) (Fin m) ℝ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap
      ).toContinuousLinearMap
  have hf : ContDiffOn ℝ p (fderiv ℝ P) U := hp.fderiv_of_isOpen ho (by simp)
  have hj : ContDiffOn ℝ p (jacobian P) U := A.contDiff.comp_contDiffOn hf
  exact (juxtapose m d k).toContinuousLinearMap.contDiff.comp_contDiffOn (hj.prodMk hn)

#print axioms restrict_def
#print axioms position_def
#print axioms compose_def
#print axioms regular_h
#print axioms juxtapose
#print axioms regular_columns

end RankAux

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-distance and eq:rank-bounds.
Specialize Lemma 2.46, restrict to its base, then assemble the data for
Lemma 2.47 and the metric and estimates retained by the rank conclusion. -/
theorem rank_bounds {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)
    (hframe : FrameStatement) (p : ℕ+) (hp : 3 ≤ p.val) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ U ⊆ 𝓤, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
    ∃ δ : Point m → ℝ, 𝓢.DefScalar U δ ∧ MapsTo δ U (Ioc 0 1) ∧
    (∀ u, δ u = cappedDistance U u) ∧
    ∃ (N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ)
      (g : Point m → Mat m) (S : Point m → Mat (m + k.val))
      (Φ : Point m × Point k → Point (m + k.val)),
      ChartBounds 𝓢 m p k H δ U h N P S Φ ∧ 𝓢.DefMap U P ∧
      𝓢.DefMap U (flatten ∘ (M ∘ P)) ∧ ContDiffOn ℝ p.val (M ∘ P) U ∧
      𝓢.DefMatrix U g ∧ (∀ u ∈ U, g u = (jacobian P u)ᵀ * M₀ u * jacobian P u) ∧
      (∀ u ∈ U, (N u)ᵀ * M₀ u * jacobian P u = 0 ∧ (N u)ᵀ * M₀ u * N u = 1) ∧
      (∀ u ∈ U, ‖g u‖ + ‖(g u)⁻¹‖ +
        δ u * (‖iteratedFDeriv ℝ 2 P u‖ + ‖fderiv ℝ N u‖) ≤ H) ∧
      (0 < m → 0 ∉ U) ∧
      (∀ u ∈ U \ {0}, ‖fderiv ℝ (M ∘ P) u‖ ≤ H * ‖u‖ ^ ((β : ℝ) - 1)) := by
  obtain ⟨H, hH, U, hU, ho, hu, δ, hd, hr, _, _, N, _, _, hN, hn, hj, _, hP,
      hM, h0, he, hc, _, hder, horth, hid, _, hb⟩ :=
    hframe 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E f p hp
  let S := fun u ↦ columns (jacobian P u) (N u)
  let g := fun u ↦ (jacobian P u)ᵀ * M (P u) * jacobian P u
  let Φ := fun z : Point m × Point k ↦ P z.1 + Matrix.toEuclideanLin (N z.1) z.2
  have hm (u) (h : u ∈ U) : M₀ u = M (P u) := f.pullback u (hU h)
  have hg (u) (h : u ∈ U) : g u = (jacobian P u)ᵀ * M₀ u * jacobian P u := by
    rw [hm u h]
  have hbounds (u) (h : u ∈ U) := hb u h (S u) (g u) rfl (hg u h)
  have hhu : 𝓢.DefMap U h := RankAux.restrict_def hu f.definableH
  have hpu := RankAux.position_def hhu f.graph
  have hmap : MapsTo P U 𝔹 := by
    rw [f.base] at hU
    exact hU
  have hmu : 𝓢.DefMap U (flatten ∘ (M ∘ P)) :=
    RankAux.compose_def (dim m k).pos hpu (F := flatten ∘ M) f.definable hmap
  have hgu : 𝓢.DefMatrix U g :=
    RankAux.pullback_def (dim m k).pos ho hpu
      (hP.of_le (by exact_mod_cast Nat.succ_pos p.val)) (M := M ∘ P) hmu
  have hch : ChartBounds 𝓢 m p k H δ U h N P S Φ := by
    refine ⟨hH, hr, RankAux.regular_h f.graph hP, hN, hhu, hn, hP,
      RankAux.regular_columns ho hP hN, fun u _ ↦ f.graph u, fun _ _ ↦ rfl,
      fun u hx ↦ left_ne_zero_of_mul (hbounds u hx).1, ?_, fun _ _ _ ↦ rfl⟩
    intro u hx
    exact (add_le_add_left
      ((le_add_of_nonneg_right (norm_nonneg (g u))).trans
        (le_add_of_nonneg_right (norm_nonneg ((g u)⁻¹)))) _).trans (hbounds u hx).2
  refine ⟨H, hH, U, hU, ho, hu, hj, δ, RankAux.restrict_def hu hd,
    fun _ h ↦ (show U ⊆ δ ⁻¹' Ioc 0 1 from he.subset) h, hc,
    N, g, S, Φ, hch, hpu, hmu, hM, hgu, hg, ?_, ?_, h0, hder⟩
  · intro u hx
    refine ⟨?_, hid u hx⟩
    have hs : (M₀ u)ᵀ = M₀ u := by
      rw [hm u hx]
      exact (f.metric _ (hmap hx)).1.symm
    have h := congrArg Matrix.transpose (horth u hx)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hs, Matrix.transpose_zero, ← Matrix.mul_assoc] at h
    exact h
  · intro u hx
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have h := (hbounds u hx).2
    linarith only [h, norm_nonneg (S u), norm_nonneg ((S u)⁻¹)]

#print axioms rank_bounds

end DefinableGradient.NormalChart
