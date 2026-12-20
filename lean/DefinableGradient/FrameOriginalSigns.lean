module

public import DefinableGradient.FrameOriginalSelect
public import DefinableGradient.FrameWeighted

/-! # Simultaneous signs of the two partial derivatives on one cylindrical cell -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameWeighted
open Time Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m}
  {W U : Set (Point m)} {g : Point m → ℝ} {f : Point m → Point n}

/-- Lemma 2.46 (nri:s2:frame, eq:chart:sign). Take the cylindrical
decomposition compatible with the domain and the nonnegative loci
of all the scalar tests. The selected open cell is contained in W. -/
theorem sign_cell (hm : 0 < m) (ht : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (hW : J ∩ b ⁻¹' W ∈ 𝓓) (hd : 𝓢.DefSet W) {ι : Type} [Finite ι]
    {p : ι → Point m → ℝ} (hp : ∀ i, 𝓢.DefScalar W (p i)) :
    ∃ U ⊆ W, FrameCells.CellAt 𝓢 2 U ∧ IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ U, s * p i x = |p i x| := by
  let A : Option ι → Set (Point m) := fun i ↦ i.elim W (fun j ↦ {x ∈ W | 0 ≤ p j x})
  have ha (i) : 𝓢.DefSet (A i) := by
    rcases i with _|j
    · exact hd
    have h : Test 𝓢 (fun x ↦ ∃ y : ℝ, (x ∈ W ∧ y = p j x) ∧ 0 ≤ y) := by
      apply exists_real hm
      exact (scalar (hp j) (Nat.succ_pos _) hm (first m 1) (second m 1 0)).conj
        ((Formula.const 0).le (second m 1 0) 𝓢)
    apply iff_test (Q := fun x ↦ x ∈ A (some j)) h
    intro x
    exact ⟨fun ⟨_, ⟨hx, rfl⟩, h₀⟩ ↦ ⟨hx, h₀⟩, fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩⟩
  obtain ⟨U,hc,ho,hu,hl,h⟩ := FrameCells.select 2 ht hb A ha
  have hs := FrameCells.included ht hl hW (h none)
  refine ⟨U,hs,hc,ho,hu,hl,?_⟩
  intro i
  rcases h (some i) with hi | hi
  · exact ⟨1,Or.inl rfl,fun x hx ↦ by rw [one_mul,abs_of_nonneg (hi hx).2]⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  intro x hx
  have hn : p i x < 0 := lt_of_not_ge fun he ↦ disjoint_left.mp hi hx ⟨hs hx,he⟩
  rw [neg_one_mul,abs_of_neg hn]

#print axioms sign_cell

/-- Lemma 2.46 (nri:s2:frame, eq:chart:sign). Include every entry,
coordinate direction and derivative order in that decomposition.
Both products of partials are nonnegative throughout the cell. -/
theorem signs_original (hm : 0 < m) (hn : 0 < n) (ht : IsTimeFilter J 𝓓)
    (hb : CompleteOpenType 𝓢 J 𝓓 J b) (hW : J ∩ b ⁻¹' W ∈ 𝓓) (ho : IsOpen W)
    (hd : 𝓢.DefSet W) (hf : 𝓢.DefMap W f) (hr : ContDiffOn ℝ 2 f W) :
    ∃ U ⊆ W, FrameCells.CellAt 𝓢 2 U ∧ IsOpen U ∧ 𝓢.DefSet U ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
      ∀ j : Fin n, ∀ i : Fin m, let e := EuclideanSpace.basisFun (Fin m) ℝ i
        let p := D (fun x ↦ f x j) e
        (∀ u ∈ U, ∀ v ∈ U, 0 ≤ p u * p v ∧ 0 ≤ D p e u * D p e v) ∧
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
  obtain ⟨U, hu, hcell, huo, hud, hul, hs⟩ := sign_cell hm ht hb hW hd hq
  refine ⟨U, hu, hcell, huo, hud, hul, ?_⟩
  intro j i
  obtain ⟨s, hs', h₁⟩ := hs ((j,i), false)
  obtain ⟨a, ha', h₂⟩ := hs ((j,i), true)
  refine ⟨?_,s,a,hs',ha',h₁,h₂⟩
  intro u hu' v hv
  have pos {r x y : ℝ} (hr : r = 1 ∨ r = -1) (hx : r * x = |x|) (hy : r * y = |y|) :
      0 ≤ x * y := by
    have he : r * r = 1 := by rcases hr with rfl|rfl <;> norm_num
    have h := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    rwa [← hx,← hy,mul_mul_mul_comm,he,one_mul] at h
  exact ⟨pos hs' (h₁ u hu') (h₁ v hv),pos ha' (h₂ u hu') (h₂ v hv)⟩

#print axioms signs_original

end DefinableGradient.NormalChart.FrameWeighted
