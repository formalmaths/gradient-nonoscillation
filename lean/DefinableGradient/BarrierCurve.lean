module

public import DefinableGradient.BarrierCurveDerivative

/-! # The curve conclusion of the barrier lemma on a prepared collar -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open NormalChart

/-- Lemma 2.58 (nri:s2:barrier). All tested curves
have convex normal zero set on the prepared collar satisfying the energy,
cutoff derivative and crossing estimates of the earlier source steps. -/
theorem barrier_curve {S : OMinimal} {m : ℕ} {k : ℕ+} {W U : Set (Point m)}
    {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ} (hG : Data S m k U D G)
    (hs : W ⊆ U) (ho : IsOpen W) {H V K q ρ : Point m → ℝ}
    (hH : ContinuousOn H W) (hHpos : ∀ b ∈ W, 0 < H b)
    (hV : ContinuousOn V W) (hVpos : ∀ b ∈ W, 1 ≤ V b)
    (hK : ContinuousOn K W) (hKpos : ∀ b ∈ W, 1 ≤ K b)
    (hq : ContDiffOn ℝ 1 q W) (hqpos : ∀ b ∈ W, 1 ≤ q b)
    (hDq : ∀ b ∈ W, ‖fderiv ℝ q b‖ ≤ (q b) ^ 2)
    (henergy : ∀ b ∈ W, ∀ y : Point k, ‖y‖ < ρ b →
      V b * ‖fderiv ℝ (fun x ↦ G (concatenate x y)) b‖ ≤
        1 / 4 * ‖gradient (fun z ↦ G (concatenate b z)) y‖ ^ 2 + H b * ‖y‖ ^ 2)
    (hcross : ∀ b ∈ W, ∀ y : Point k, 0 < ‖y‖ → ‖y‖ < ρ b →
      G (concatenate b y) + q b * ‖y‖ ^ 2 = 0 →
      16 * (H b + 2 * (K b) ^ 2 + V b + 4 + 2 * K b) * (q b) ^ 2 * ‖y‖ ^ 2 ≤
        ‖gradient (fun z ↦ G (concatenate b z)) y‖ ^ 2)
    {l u : ℝ} (hlu : l < u) (B : ℝ → Point m) (n : ℝ → Point k)
    (hB : ContDiffOn ℝ 1 B (Icc l u)) (hn : ContDiffOn ℝ 1 n (Icc l u))
    (hBD : ∀ t ∈ Icc l u, concatenate (B t) (n t) ∈ D) (hBW : MapsTo B (Icc l u) W)
    (hmotion : ∀ t ∈ Icc l u, ‖n t‖ < ρ (B t) ∧ ‖derivWithin B (Icc l u) t‖ ≤ V (B t) ∧
      ‖derivWithin n (Icc l u) t + gradient (fun y ↦ G (concatenate (B t) y)) (n t)‖ ≤
        K (B t) * ‖n t‖) : Convex ℝ {t ∈ Icc l u | n t = 0} := by
  let I := Icc l u
  let w := fun t ↦ G (concatenate (B t) (n t)) + q (B t) * ‖n t‖ ^ 2
  let z := fun t ↦ gradient (fun y ↦ G (concatenate (B t) y)) (n t)
  let L := fun b ↦ H b + 2 * (K b) ^ 2 + V b + 4 + 2 * K b
  let C := fun t ↦ L (B t) * (q (B t)) ^ 2
  have hL : ContinuousOn L W := (((hH.add (continuousOn_const.mul (hK.pow 2))).add hV).add
    continuousOn_const).add (continuousOn_const.mul hK)
  have hC : ContinuousOn C I :=
    ((hL.mul (hq.continuousOn.pow 2)).comp hB.continuousOn hBW)
  have hpos (t) (ht : t ∈ I) : 0 < C t := by
    have he := hBW ht
    have h1 := hHpos _ he
    have h2 := zero_lt_one.trans_le (hKpos _ he)
    have h3 := zero_lt_one.trans_le (hVpos _ he)
    have h4 := zero_lt_one.trans_le (hqpos _ he)
    dsimp [C,L]
    positivity
  have hw : ContDiffOn ℝ 1 w I := barrier_energy_smooth hG.potential.1 hq hB hn hBD hBW
  have hdec (t) (ht : t ∈ I) : derivWithin w I t ≤ -(1 / 8) * ‖z t‖ ^ 2 -
      1 / 16 * ‖derivWithin n I t‖ ^ 2 + C t * ‖n t‖ ^ 2 := by
    let b := B t
    let y := n t
    let db := derivWithin B I t
    have hbW : b ∈ W := hBW ht
    have hG' := (hG.potential.1.differentiableOn one_ne_zero _ (hBD t ht))
    have hq' := (hq.differentiableOn one_ne_zero b hbW).differentiableAt (ho.mem_nhds hbW)
    have heq := barrier_energy_derivative (uniqueDiffOn_Icc hlu t ht)
      (hB.differentiableOn one_ne_zero t ht) (hn.differentiableOn one_ne_zero t ht)
      (hG'.differentiableAt (hG.domain.1.mem_nhds (hBD t ht))) hq'
    obtain ⟨hr,hdB,hv⟩ := hmotion t ht
    have hdb : fderiv ℝ (fun x ↦ G (concatenate x y)) b db ≤
          1 / 4 * ‖z t‖ ^ 2 + H b * ‖y‖ ^ 2 := by
      let M := fderiv ℝ (fun x ↦ G (concatenate x y)) b
      calc
        _ ≤ ‖M db‖ := le_abs_self _
        _ ≤ ‖M‖ * ‖db‖ := M.le_opNorm _
        _ ≤ ‖M‖ * V b := mul_le_mul_of_nonneg_left hdB (norm_nonneg _)
        _ = V b * ‖M‖ := mul_comm _ _
        _ ≤ _ := henergy b hbW y hr
    have hdq : fderiv ℝ q b db ≤ V b * (q b) ^ 2 := by
      calc
        _ ≤ ‖fderiv ℝ q b db‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ q b‖ * ‖db‖ := (fderiv ℝ q b).le_opNorm _
        _ ≤ (q b) ^ 2 * V b := mul_le_mul (hDq b hbW) hdB (norm_nonneg _) (sq_nonneg _)
        _ = _ := mul_comm _ _
    have hbound := energy_derivative_bound (n := y) rfl (zero_le_one.trans (hqpos b hbW))
      hv hdb hdq heq
    have hle := energy_decrease (hHpos b hbW).le (zero_le_one.trans (hKpos b hbW))
      (hqpos b hbW) hv hbound
    simpa only [w,z,b,db,y,I,C,L,mul_pow,mul_assoc] using hle
  have hzero (t) (ht : t ∈ I) (hy : n t = 0) : w t = 0 := by
    simp [w,hy,hG.vanishes _ (hs (hBW ht))]
  have hdown (t) (ht : t ∈ I) (hy : n t ≠ 0) (hw0 : w t = 0) :
      derivWithin w I t ≤ -C t * ‖n t‖ ^ 2 ∧ -C t * ‖n t‖ ^ 2 < 0 := by
    have hz : 16 * C t * ‖n t‖ ^ 2 ≤ ‖z t‖ ^ 2 := by
      simpa only [C,L,z,mul_assoc] using
        hcross (B t) (hBW ht) (n t) (norm_pos_iff.mpr hy) (hmotion t ht).1 hw0
    exact ⟨by linarith only [hdec t ht,hz,sq_nonneg ‖derivWithin n I t‖],
      mul_neg_of_neg_of_pos (neg_neg_of_pos (hpos t ht)) (sq_pos_of_pos (norm_pos_iff.mpr hy))⟩
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu.le) hC
  apply Time.connected_zero_set (k := k) (c := 1 / 16) (by norm_num) (hpos t ht)
    isCompact_Icc (convex_Icc _ _) (by rw [interior_Icc]; exact nonempty_Ioo.mpr hlu)
    hn hw _ rfl
  · intro s hs'
    have hh := mul_le_mul_of_nonneg_right (show C s ≤ C t from hmax hs') (sq_nonneg ‖n s‖)
    linarith only [hh,hdec s hs',sq_nonneg ‖z s‖]
  · exact fun t ht ↦ hzero t ht.1 ht.2
  · exact fun t ht hw0 ↦ (hdown t ht.1 (fun hz ↦ ht.2 ⟨ht.1,hz⟩) hw0).1.trans_lt
      (hdown t ht.1 (fun hz ↦ ht.2 ⟨ht.1,hz⟩) hw0).2

#print axioms barrier_curve
end DefinableGradient.Barrier
