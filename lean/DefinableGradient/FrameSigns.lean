module

public import DefinableGradient.TransferBase
public import DefinableGradient.RankJacobian
public import DefinableGradient.GenericLine
import DefinableGradient.DimensionOriginal
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The common signs of first and second directional derivatives in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal
namespace FrameWeighted

variable {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {W U : Set (Point m)} {g : Point m → ℝ} {f : Point m → Point n}

/-- Lemma 2.46 (nri:s2:frame), a scalar partial derivative along a fixed vector. -/
def D (g : Point m → ℝ) (e x : Point m) : ℝ := fderiv ℝ g x e

/-- Lemma 2.46 (nri:s2:frame), the directional derivative on a translated line. -/
theorem line {x e : Point m} {s t : ℝ} (h : DifferentiableAt ℝ g (x + (s * t) • e)) :
    HasDerivAt (fun z : ℝ ↦ g (x + (s * z) • e)) (s * D g e (x + (s * t) • e)) t := by
  have hl : HasDerivAt (fun z : ℝ ↦ x + (s * z) • e) (s • e) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul s).smul_const e).const_add x
  simpa only [D, Function.comp_def, map_smul, smul_eq_mul] using
    h.hasFDerivAt.comp_hasDerivAt t hl

/-- Lemma 2.46 (nri:s2:frame), the secant formula defines partial derivatives. -/
theorem D_def (hm : 0 < m) (ho : IsOpen W) (hg : 𝓢.DefScalar W g)
    (hr : DifferentiableOn ℝ g W) (e : Point m) : 𝓢.DefScalar W (D g e) := by
  apply scalar_of_test
  apply iff_test (Generic.line_graph hm ho hg e (Nat.succ_pos _) (first m 1) (second m 1 0))
  intro t
  apply and_congr_right
  intro ht
  let x := fstCoord m 1 t
  have h : DifferentiableAt ℝ g (x + ((1 : ℝ) * 0) • e) := by
    simpa only [mul_zero, zero_smul, add_zero] using hr.differentiableAt (ho.mem_nhds ht)
  have h' := line h
  simp only [one_mul, zero_smul, add_zero] at h'
  exact ⟨fun hy ↦ hy.unique h', fun he ↦ he.symm ▸ h'⟩

/-- Lemma 2.46 (nri:s2:frame), the partial derivative is C¹ on W. -/
theorem D_smooth (ho : IsOpen W) (hr : ContDiffOn ℝ 2 g W) (e : Point m) :
    ContDiffOn ℝ 1 (D g e) W :=
  (hr.fderiv_of_isOpen ho (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiffOn_const

/-- Lemma 2.46 (eq:chart:sign), select one of the weak signs for each scalar. -/
theorem one_sign (hm : 0 < m) (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hW : J ∩ b ⁻¹' W ∈ 𝓓) (hd : 𝓢.DefSet W) (hg : 𝓢.DefScalar W g) :
    ∃ V : Set (Point m), 𝓢.DefSet V ∧ J ∩ b ⁻¹' V ∈ 𝓓 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ V, s * g x = |g x| := by
  let A := {x ∈ W | 0 ≤ g x}
  have ha : 𝓢.DefSet A := by
    have h : Test 𝓢 (fun x ↦ ∃ y : ℝ, (x ∈ W ∧ y = g x) ∧ 0 ≤ y) := by
      apply exists_real hm
      exact (scalar hg (Nat.succ_pos _) hm (first m 1) (second m 1 0)).conj
        ((Formula.const 0).le (second m 1 0) 𝓢)
    apply iff_test (Q := fun x ↦ x ∈ A) h
    intro x
    exact ⟨fun ⟨_, ⟨hx, rfl⟩, h₀⟩ ↦ ⟨hx, h₀⟩, fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩⟩
  rcases (hb A ha).1 with h | h
  · exact ⟨A, ha, h, 1, Or.inl rfl, fun x hx ↦ by rw [one_mul, abs_of_nonneg hx.2]⟩
  · refine ⟨W \ A, 𝓢.difference hd ha, ?_, -1, Or.inr rfl, ?_⟩
    · refine ht.upward (ht.inter hW h) ?_ inter_subset_left
      exact fun _ hx ↦ ⟨hx.1.1, hx.1.2, fun hy ↦ hx.2.2 ⟨hx.1.1, hy⟩⟩
    · intro x hx
      have hlt : g x < 0 := lt_of_not_ge fun he ↦ hx.2 ⟨hx.1, he⟩
      rw [neg_one_mul, abs_of_neg hlt]

/-- Lemma 2.46 (eq:chart:sign), use the interior of the selected finite
intersection. Its discarded part has dimension strictly below m. -/
theorem finite_signs (hm : 0 < m) (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hW : J ∩ b ⁻¹' W ∈ 𝓓) (hd : 𝓢.DefSet W) {ι : Type} [Finite ι]
    {p : ι → Point m → ℝ} (hp : ∀ i, 𝓢.DefScalar W (p i)) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ U, s * p i x = |p i x| := by
  let _ := Fintype.ofFinite ι
  choose V hv hv' hs using (fun i ↦ one_sign hm ht hb hW hd (hp i))
  let A := {x ∈ W | ∀ i, x ∈ V i}
  have ha : 𝓢.DefSet A := (show Test 𝓢 (fun x ↦ x ∈ W) from hd).conj
    (Test.all (fun i x ↦ x ∈ V i) hv)
  have hA : J ∩ b ⁻¹' A ∈ 𝓓 := by
    obtain ⟨L, hl, hsub, hvL⟩ := ht.restrictFinite hW _ hv' Finset.univ
    exact ht.upward hl (fun t h ↦ ⟨(hsub h).1, (hsub h).2,
      fun i ↦ (hvL i (Finset.mem_univ _) h).2⟩) inter_subset_left
  have hfr := (hb _ (OMinimal.frontier_def ha)).2 (Boundary.dimension_original 𝓢 m A ha).1
  refine ⟨interior A, fun _ h ↦ (interior_subset h).1, isOpen_interior, 𝓢.interior_def ha, ?_, ?_⟩
  · apply ht.upward (ht.inter hA hfr) _ inter_subset_left
    rintro t ⟨⟨htJ, htA⟩, _, htF⟩
    refine ⟨htJ, ?_⟩
    by_contra hn
    exact htF ⟨htJ, subset_closure htA, hn⟩
  · intro i
    obtain ⟨s, hs', he⟩ := hs i
    exact ⟨s, hs', fun x hx ↦ he x ((interior_subset hx).2 i)⟩

#print axioms D
#print axioms line
#print axioms D_def
#print axioms D_smooth
#print axioms one_sign
#print axioms finite_signs

/-- Lemma 2.46 (eq:chart:sign), apply the finite sign argument to the two
derivative orders of each coordinate along each basis vector. -/
theorem signs (hm : 0 < m) (hn : 0 < n) (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType 𝓢 J 𝓓 J b) (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W)
    (hd : 𝓢.DefSet W) (hf : 𝓢.DefMap W f) (hr : ContDiffOn ℝ 2 f W) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ j : Fin n, ∀ i : Fin m, let e := EuclideanSpace.basisFun (Fin m) ℝ i
        let p := D (fun x ↦ f x j) e
        ∃ s a : ℝ, (s = 1 ∨ s = -1) ∧ (a = 1 ∨ a = -1) ∧
          (∀ x ∈ U, s * p x = |p x|) ∧ ∀ x ∈ U, a * D p e x = |D p e x| := by
  let p := fun ji : Fin n × Fin m ↦
    D (fun x ↦ f x ji.1) (EuclideanSpace.basisFun (Fin m) ℝ ji.2)
  let q := fun z : (Fin n × Fin m) × Bool ↦
    if z.2 then D (p z.1) (EuclideanSpace.basisFun (Fin m) ℝ z.1.2) else p z.1
  have hq (z) : 𝓢.DefScalar W (q z) := by
    have hs := contDiffOn_euclidean.mp hr z.1.1
    have hg := RankAux.coord_def hm hn hf z.1.1
    have hp : 𝓢.DefScalar W (p z.1) := D_def hm ho hg (hs.differentiableOn (by simp)) _
    unfold q
    split
    · exact D_def hm ho hp (D_smooth ho hs _).differentiableOn_one _
    · exact hp
  obtain ⟨U, hu, huo, hud, hul, hs⟩ := finite_signs hm ht hb hW hd hq
  refine ⟨U, hu, huo, hud, hul, ?_⟩
  intro j i
  obtain ⟨s, hs', h₁⟩ := hs ((j,i), false)
  obtain ⟨a, ha', h₂⟩ := hs ((j,i), true)
  exact ⟨s, a, hs', ha', h₁, h₂⟩

#print axioms signs

end FrameWeighted
end DefinableGradient.NormalChart
