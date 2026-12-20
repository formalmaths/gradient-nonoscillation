module

public import DefinableGradient.GenericOpen
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Dense open restrictions with definable partial derivatives for Lemma 3.6(ii) -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Generic
open Formula Minimum OMinimal
variable {m k : ℕ} {S : OMinimal} {U V W : Set (Point m)} {f : Point m → ℝ}

/-- Lemma 3.6(ii) (lem:width-restriction). Use the graph test on a line
for a derivative in a fixed direction at each point of the open domain. -/
theorem line_graph (hm : 0 < m) (ho : IsOpen U) (hf : S.DefScalar U f)
    (e : Point m) (hk : 0 < k) {x : Point k → Point m} {l : Point k → ℝ}
    (hx : Tuple x) (hl : Term l) :
    Test S (fun z ↦ x z ∈ U ∧ HasDerivAt (fun t : ℝ ↦ f (x z + t • e)) (l z) 0) := by
  have ht : Test S (fun z ↦ ∃ u : ℝ, (x z ∈ U ∧ u = f (x z)) ∧
      GradientGraph.line U f (x z) e u (l z)) := by
    apply exists_real hk
    exact (scalar hf (Nat.succ_pos _) hm (hx.lift 1) (second k 1 0)).conj
      (GradientGraph.line_test (Nat.succ_pos _) hm hf (hx.lift 1) e (second k 1 0) (hl.lift 1))
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_, ⟨hu, rfl⟩, h⟩
    exact ⟨hu, (GradientGraph.line_iff ho hu _ _).mp h⟩
  · rintro ⟨hu, h⟩
    exact ⟨_, ⟨hu, rfl⟩, (GradientGraph.line_iff ho hu _ _).mpr h⟩

/-- Lemma 3.6(ii) (lem:width-restriction). Every nonempty open subset
contains a point with a derivative in the fixed direction, by restricting
to a sufficiently short segment and using unary regularity. -/
theorem line_dense (hm : 0 < m) (hf : S.DefScalar U f) (e : Point m)
    (hs : W ⊆ U) (ho : IsOpen W) (hn : W.Nonempty) :
    ∃ y ∈ W, ∃ l : ℝ, HasDerivAt (fun t : ℝ ↦ f (y + t • e)) l 0 := by
  obtain ⟨x, hx⟩ := hn
  have hl : Continuous (fun t : ℝ ↦ x + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : (fun t : ℝ ↦ x + t • e) ⁻¹' W ∈ 𝓝 0 :=
    (ho.preimage hl).mem_nhds (by simpa using hx)
  obtain ⟨r, hr, hrad⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : x + (u * r) • e ∈ W := by
    apply hrad
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (mul_nonneg hu.1 hr.le)]
    exact mul_le_of_le_one_left hr.le hu.2
  let g := fun u : ℝ ↦ f (x + (u * r) • e)
  have hg : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun z ↦ g (z 0)) := by
    apply scalar_of_test
    have h1 := (first 1 1).mem (by decide) one_pos (Arc.real_range S (convex_Icc (0 : ℝ) 1))
    have h2 : Tuple (fun z : Point 2 ↦ x + ((fstCoord 1 1 z 0) * r) • e) := by
      intro i
      exact (Formula.const (x i)).add
        (((first 1 1 0).mul (Formula.const r)).mul (Formula.const (e i)))
    apply iff_test (h1.conj (scalar hf (by decide) hm h2 (second 1 1 0)))
    intro z
    apply and_congr_right
    rintro ⟨u, hu, he⟩
    refine and_iff_right ?_
    rw [← he]
    exact hs (hmem _ hu)
  obtain ⟨b, hb, hc⟩ := Unary.near_smooth S g hg
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hb.1
  have hd := (hc.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hu)
  refine ⟨_, hmem u ⟨hu.1.le, (hu.2.trans hb.2).le⟩, ?_⟩
  let p := fun t : ℝ ↦ u + t / r
  have hp : HasDerivAt p (1 / r) 0 := ((hasDerivAt_id' (0 : ℝ)).div_const r).const_add u
  have hd' : DifferentiableAt ℝ g (p 0) := by simpa [p] using hd
  have he : (fun t : ℝ ↦ f (x + (u * r) • e + t • e)) = g ∘ p := by
    funext t
    simp only [g, Function.comp_apply, p, add_mul, div_mul_cancel₀ _ hr.ne', add_smul, add_assoc]
  rw [he]
  exact ⟨_, hd'.hasDerivAt.comp 0 hp⟩

/-- Lemma 3.6(ii) (lem:width-restriction), the directional derivative
exists and is definable on a dense open definable subset. -/
theorem generic_line (hm : 0 < m) (ho : IsOpen U) (hf : S.DefScalar U f) (e : Point m) :
    ∃ V, Good S U V ∧ ∃ d : Point m → ℝ, S.DefScalar V d ∧
      ∀ x ∈ V, HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (d x) 0 := by
  let A := {x : Point m | ∃ l : ℝ, x ∈ U ∧ HasDerivAt (fun t : ℝ ↦ f (x + t • e)) l 0}
  have ha : S.DefSet A :=
    exists_real hm (P := fun x l ↦ x ∈ U ∧ HasDerivAt (fun t : ℝ ↦ f (x + t • e)) l 0)
      (line_graph hm ho hf e (Nat.succ_pos _) (first m 1) (second m 1 0))
  have hgood : Good S U (interior A) := by
    apply good_interior (V := A) ho (fun _ h ↦ h.choose_spec.1) ha
    intro D hs hd hn
    obtain ⟨y, hy, l, hl⟩ := line_dense hm hf e hs hd hn
    exact ⟨y, hy, l, hs hy, hl⟩
  let d := fun x ↦ deriv (fun t : ℝ ↦ f (x + t • e)) 0
  have hd (x) (hx : x ∈ interior A) : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (d x) 0 := by
    obtain ⟨_, _, h⟩ := interior_subset hx
    exact h.differentiableAt.hasDerivAt
  refine ⟨_, hgood, d, ?_, hd⟩
  apply scalar_of_test
  apply iff_test (((first m 1).mem (Nat.succ_pos _) hm hgood.defSet).conj
    (line_graph hm ho hf e (Nat.succ_pos _) (first m 1) (second m 1 0)))
  intro z
  apply and_congr_right
  intro h
  exact ⟨fun hh ↦ hh.2.unique (hd _ h), fun hh ↦ ⟨hgood.sub h, hh.symm ▸ hd _ h⟩⟩

#print axioms line_graph
#print axioms line_dense
#print axioms generic_line

end DefinableGradient.Generic
