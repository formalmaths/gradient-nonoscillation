module

public import DefinableGradient.InverseColumns
public import DefinableGradient.InverseCoordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # The small collar of the inverse branch in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}

/-- Lemma 2.45 (it:chart:left), the numerical inequalities for the three radii. -/
theorem collar_constants (hH : 1 ≤ H) {a τ η : ℝ} (ha : a = (8 * H ^ 2)⁻¹)
    (ht : τ = (4 * H)⁻¹ * a) (he : η = (8 * H ^ 2)⁻¹ * τ) :
    0 < a ∧ 0 < τ ∧ H * η < 1 / 2 ∧ 2 * (H + H ^ 2) * η ≤ τ ∧ 2 * (H + 1) * η ≤ a := by
  have hpos := zero_lt_one.trans_le hH
  have hap : 0 < a := by rw [ha]; positivity
  have htp : 0 < τ := by rw [ht]; positivity
  have hep : 0 < η := by rw [he]; positivity
  have hb : 8 * H ^ 2 * a = 1 := by rw [ha, mul_inv_cancel₀ (by positivity)]
  have hc : 4 * H * τ = a := by rw [ht, mul_inv_cancel_left₀ (by positivity)]
  have hd : 8 * H ^ 2 * η = τ := by rw [he, mul_inv_cancel_left₀ (by positivity)]
  have h1 : 1 ≤ 8 * H ^ 2 := by nlinarith
  have ha1 : a ≤ 1 := by nlinarith only [hb, mul_le_mul_of_nonneg_right h1 hap.le]
  have hta : τ ≤ a := by nlinarith only [hc, mul_le_mul_of_nonneg_right hH htp.le, htp]
  have het : η ≤ τ := by nlinarith only [hd, mul_le_mul_of_nonneg_right h1 hep.le]
  refine ⟨hap, htp, ?_, ?_, ?_⟩
  · nlinarith only [hc, ha1, mul_le_mul_of_nonneg_left het hpos.le]
  · exact (mul_le_mul_of_nonneg_right (show 2 * (H + H ^ 2) ≤ 8 * H ^ 2 by nlinarith)
      hep.le).trans_eq hd
  · exact ((mul_le_mul_of_nonneg_right (show 2 * (H + 1) ≤ 8 * H ^ 2 by nlinarith)
      hep.le).trans_eq hd).trans hta

/-- Lemma 2.45 (it:chart:left), restricting S to each of the two coordinate
subspaces bounds both DP and the action of the normal frame. -/
theorem ChartBounds.collar_columns (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (u : Point m) (hu : u ∈ U) :
    ‖fderiv ℝ P u‖ ≤ H ∧ ∀ v, ‖toEuclideanLin (N u) v‖ ≤ H * ‖v‖ := by
  have hsu : ‖S u‖ ≤ H := by
    have hnon := mul_nonneg (hb.range u).1
      (add_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ P) u)) (norm_nonneg (fderiv ℝ N u)))
    exact ((le_add_of_nonneg_right (norm_nonneg (S u)⁻¹)).trans
      (le_add_of_nonneg_right hnon)).trans (hb.estimate u hu)
  have hblock (s : Point m) (t : Point k) :
      ‖fderiv ℝ P u s + toEuclideanLin (N u) t‖ ≤ H * ‖concatenate s t‖ := by
    have hpe : toEuclideanLin (jacobian P u) s = fderiv ℝ P u s := by simp [jacobian]
    rw [← hpe, ← columns_action, ← hb.block _ hu]
    have h := (toEuclideanLin (S u)).toContinuousLinearMap.le_opNorm (concatenate s t)
    rw [l2_opNorm_def] at hsu
    exact h.trans (mul_le_mul_of_nonneg_right hsu (norm_nonneg _))
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hb.bound) ?_
    intro s
    have h := hblock s 0
    have he : ‖concatenate s (0 : Point k)‖ = ‖s‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero]
      simp
    simpa only [map_zero, add_zero, he] using h
  · intro v
    have he : ‖concatenate (0 : Point m) v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero]
      simp
    simpa only [map_zero, zero_add, he] using hblock 0 v

/-- Lemma 2.45 (it:chart:left), mean value estimate on the segment in U.
The final coordinate block of the graph is h. -/
theorem ChartBounds.collar_graph (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (u : Point m) (hu : u ∈ U) (b : Point m) (hb' : ‖b - u‖ < δ u / 2) :
    b ∈ U ∧ δ u / 2 < δ b ∧ ‖h b - h u‖ ≤ H * ‖b - u‖ := by
  have hu' : 0 < δ u := by rwa [hU] at hu
  have hh : δ u / 2 < δ b := by linarith [(abs_le.mp (hδ b u)).1]
  have hs : Metric.ball u (δ u) ⊆ U := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [hU, mem_ofPred_eq]
    linarith [(abs_le.mp (hδ z u)).1]
  have hmem : b ∈ Metric.ball u (δ u) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hb'.trans (half_lt_self hu')
  have hseg := ((convex_ball u (δ u)).segment_subset (Metric.mem_ball_self hu') hmem).trans hs
  have hd : ∀ z ∈ segment ℝ u b, DifferentiableAt ℝ P z :=
    fun z hz ↦ (hb.regularP.differentiableOn (by simp)).differentiableAt
      ((open_U hδ hU).mem_nhds (hseg hz))
  have hP := (convex_segment u b).norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz ↦ (hb.collar_columns z (hseg hz)).1) (left_mem_segment ℝ u b)
    (right_mem_segment ℝ u b)
  rw [hb.graph _ (hs hmem), hb.graph _ hu, Fourth.cat_sub] at hP
  refine ⟨hs hmem, hh, le_trans ?_ hP⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
  exact le_add_of_nonneg_left (sq_nonneg _)

#print axioms collar_constants
#print axioms ChartBounds.collar_columns
#print axioms ChartBounds.collar_graph


/-- Lemma 2.45 (nri:s2:inverse, it:chart:left), the small collar lies in
the image tube and its point is the unique inverse in the branch ball. -/
theorem ChartBounds.inverse_collar (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u}) (a τ η : ℝ)
    (ha : a = (8 * H ^ 2)⁻¹) (ht : τ = (4 * H)⁻¹ * a) (he : η = (8 * H ^ 2)⁻¹ * τ)
    (hV : V = joint '' {p : Point m × Point k | p.1 ∈ U ∧
      ‖p.2 - h p.1‖ < τ * δ p.1})
    (hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ < a * δ u ∧
        Φ q = concatenate u y) :
    ∀ u ∈ U, ∀ v : Point k, ‖v‖ < η * δ u → Φ (u, v) ∈ V ∧ Y (Φ (u, v)) = (u, v) := by
  intro u hu v hv
  obtain ⟨hap, htp, hη, hτ, ha'⟩ := collar_constants hb.bound ha ht he
  have hH : 0 < H := zero_lt_one.trans_le hb.bound
  have hu' : 0 < δ u := by rwa [hU] at hu
  let b := fstCoord m k (Φ (u, v))
  let c := last m k (Φ (u, v))
  have hz : Φ (u, v) = concatenate b c := (split_coords _).symm
  have hpair : ‖concatenate (b - u) (c - h u)‖ ≤ H * ‖v‖ := by
    rw [← Fourth.cat_sub, ← hz, ← hb.graph _ hu, hb.chart _ hu, add_sub_cancel_left]
    exact (hb.collar_columns u hu).2 v
  have hbu := (Fourth.norm_first _ _).trans hpair
  have hcu : ‖c - h u‖ ≤ H * ‖v‖ := by
    refine le_trans ?_ hpair
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hhalf : H * ‖v‖ < δ u / 2 := by
    have hh := mul_lt_mul_of_pos_left hv hH
    rw [← mul_assoc] at hh
    linarith only [hh, mul_lt_mul_of_pos_right hη hu']
  obtain ⟨hbU, hdb, hgraph⟩ := hb.collar_graph hδ hU u hu b (hbu.trans_lt hhalf)
  have shrink (r L : ℝ) (hr : 0 < r) (hL : 0 < L) (hle : 2 * L * η ≤ r) :
      L * ‖v‖ < r * δ b := by
    have hh := mul_lt_mul_of_pos_left hv hL
    linarith only [hh, mul_le_mul_of_nonneg_right hle hu'.le, mul_lt_mul_of_pos_left hdb hr]
  have hcb : ‖c - h b‖ < τ * δ b := by
    calc
      _ ≤ ‖c - h u‖ + ‖h u - h b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (H + H ^ 2) * ‖v‖ := by
        rw [norm_sub_rev (h u), add_mul, sq, mul_assoc]
        exact add_le_add hcu (hgraph.trans (mul_le_mul_of_nonneg_left hbu hH.le))
      _ < _ := shrink τ _ htp (by positivity) hτ
  have hball : ‖joint (u, v) - concatenate b (0 : Point k)‖ < a * δ b := by
    change ‖concatenate u v - concatenate b (0 : Point k)‖ < _
    rw [Fourth.cat_sub, sub_zero]
    calc
      _ ≤ ‖u - b‖ + ‖v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Fourth.norm_cat, add_sq]
        linarith only [mul_nonneg (norm_nonneg (u - b)) (norm_nonneg v)]
      _ ≤ (H + 1) * ‖v‖ := by
        rw [norm_sub_rev u, add_mul, one_mul]
        exact add_le_add hbu le_rfl
      _ < _ := shrink a _ hap (by positivity) ha'
  have hmem : concatenate b c ∈ V := by
    rw [hV]
    exact ⟨(b, c), ⟨hbU, hcb⟩, rfl⟩
  rw [hz]
  exact ⟨hmem, (hY b hbU c hmem (u, v)).mpr ⟨hu, hball, hz⟩⟩

#print axioms ChartBounds.inverse_collar

end DefinableGradient.NormalChart
