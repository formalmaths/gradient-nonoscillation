module

public import DefinableGradient.VerticalLiftBall
public import DefinableGradient.FourthCoordinate

/-! # The inverse vertical coordinate and the dimension condition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-coordinate), the normalized
coordinate s̃ in the proof. -/
def label (p e : Point C.k) (q : Point (C.m + 1)) :=
  (C.a (base C.m q))⁻¹ * (height C.m q - ⟪e,C.h (base C.m q)⟫) - ⟪e,p⟫

/-- Lemma 3.33 (lem:s3-lift, eq:s3-lift), the projected coordinates
of the lifted point and its recovered label. -/
theorem coordinates (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s))))
    {b} (hb : b ∈ C.U) (s : ℝ) :
    base C.m (Y b s) = b ∧ height C.m (Y b s) = ⟪e,C.h b⟫ + C.a b * (⟪e,p⟫ + s) ∧
    label C p e (Y b s) = s := by
  have hx : base C.m (Y b s) = b := by rw [hY b hb]; exact fstCoord_concat _ _
  have hr : height C.m (Y b s) = ⟪e,C.h b⟫ + C.a b * (⟪e,p⟫ + s) := by
    rw [hY b hb]
    exact Fin.append_right _ _ (0 : Fin 1)
  refine ⟨hx,hr,?_⟩
  rw [label,hx,hr,add_sub_cancel_left,inv_mul_cancel_left₀ (C.width.2.1 b hb).ne',
    add_sub_cancel_left]

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cut-coordinate), reconstruct q
from its base and recovered label without a restriction on the height. -/
theorem recover (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s))))
    (q) (hb : base C.m q ∈ C.U) : Y (base C.m q) (label C p e q) = q := by
  rw [hY _ hb,label,add_sub_cancel, mul_inv_cancel_left₀ (C.width.2.1 _ hb).ne',
    add_sub_cancel]
  exact reconstruct q

/-- Lemma 3.33 (lem:s3-lift), if the selected strip is included in E
its image contains an open neighborhood of every one of its points.
Hence the dimension clause forces a false flag on thin E. -/
theorem thin (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s))))
    {O : Set (Point C.m)} (hO : O ∈ C.family) (ho : IsOpen O)
    {α β : Point C.m → ℝ} (ha : ContinuousOn α O) (hb : ContinuousOn β O)
    {flag : Bool} (hh : ∀ y ∈ O, α y ∈ Icc 0 1 ∧ α y < β y ∧
      ∀ s ∈ Ioo (α y) (β y), (Y y s ∈ E ↔ flag = true))
    (hd : dimension E < ((C.m + 1 : ℕ) : EReal)) : flag = false := by
  by_contra h
  have hf : flag = true := Bool.eq_true_of_not_eq_false h
  obtain ⟨b,hb'⟩ := C.complete_family.member_nonempty hO
  obtain ⟨s,h1,h2⟩ := exists_between (hh _ hb').2.1
  let q := Y b s
  have hq := coordinates C hY (hO.1 hb') s
  have hx : base C.m q ∈ O := hq.1.symm ▸ hb'
  have hU := C.base.1.mem_nhds (hO.1 hx)
  have hbase := (base C.m).continuous.continuousAt (x := q)
  have hl : ContinuousAt (label C p e) q := by
    have ha' := (C.width.1.continuousOn.continuousAt hU).comp hbase
    have hh' := (C.graph.1.continuousOn.continuousAt hU).comp hbase
    exact ((ha'.inv₀ (C.width.2.1 _ (hO.1 hx)).ne').mul
      ((height C.m).continuous.continuousAt.sub
        (continuousAt_const.inner (𝕜 := ℝ) hh'))).sub continuousAt_const
  have hlo := (ha.continuousAt (ho.mem_nhds hx)).comp hbase
  have hhi := (hb.continuousAt (ho.mem_nhds hx)).comp hbase
  have he : q ∈ interior E := by
    apply mem_interior_iff_mem_nhds.mpr
    have hs : label C p e q ∈ Ioo (α (base C.m q)) (β (base C.m q)) := by
      unfold q
      rw [hq.1,hq.2.2]
      exact ⟨h1,h2⟩
    filter_upwards [hbase (ho.mem_nhds hx),hlo.eventually_lt hl hs.1,
      hl.eventually_lt hhi hs.2] with z hz hzl hzh
    have hv := ((hh _ hz).2.2 _ ⟨hzl,hzh⟩).mpr hf
    rwa [recover C hY z (hO.1 hz)] at hv
  rw [Boundary.small_interior E hd] at he
  exact he

#print axioms label
#print axioms coordinates
#print axioms recover
#print axioms thin

end DefinableGradient.Visits.Vertical
