module

public import DefinableGradient.WorkOrderRestrict

/-! # The common domain and the fifteen conclusions of the work theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

variable {k : ℕ} {g : Fin k → Point C.m → ℝ} {τ : Fin k → Point C.m → Point C.k}
    {α β : Fin r → Point C.m → ℝ} {σ : Fin r → Point C.m × ℝ → Point C.k}
    {q : ℕ+} {l : Point C.m → Point q} {B R : ℝ}

set_option maxHeartbeats 1600000 in
-- The dependent witnesses in the fifteen clauses share the same base and reserve.
/-- Theorem 3.32 (nri:tilted:order). Complete the construction from
the chosen bands and the amplified observation, using their own kernels
and inverse labels. -/
theorem finish (hm : M = 1 + C.k.val * Metric.diam C.K)
    (hp : ∀ y ∈ C.V, Pieces {E | (y, E) ∈ C.E} (fun i ↦ α i y) (fun i ↦ β i y) (fun j ↦ g j y))
    (hb : ∀ y ∈ C.V, ∀ i, StrictMonoOn (fun t ↦ e i (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e i (y, t)) (Ioo 0 1) (Ioo (α i y) (β i y)))
    (ha : ∀ i, ContinuousOn (α i) C.V ∧ ContinuousOn (β i) C.V)
    (hab : ∀ i, C.S.DefScalar C.V (α i) ∧ C.S.DefScalar C.V (β i))
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (C.V ×ˢ Ioo 0 1))
    (hd : ∀ i, Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (singletonCoord ∘ e i))
    (hσ : ∀ i, ContDiffOn ℝ 2 (σ i) (C.V ×ˢ Ioo 0 1) ∧ MapsTo (σ i) (C.V ×ˢ Ioo 0 1) C.K ∧
      Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (σ i))
    (hval : ∀ i, ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e i z)) (C.V ×ˢ Ioo 0 1))
    (hband : ∀ i, ∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, σ i (y, v) = C.σ (y, e i (y, v)) ∧
      ‖deriv (fun t ↦ σ i (y, t)) v‖ ≤ C.k.val * Metric.diam C.K ∧
      Chain C.toProfile (e i) (σ i) y v (e i (y, v)))
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) C.V)
    (ht : ∀ j, ∀ y ∈ C.V, ∀ E, E = g j y → gradient (g j) y = C.qstar (y, E) +
      C.a y • toEuclideanLin (jacobian (τ j) y)ᵀ (C.Astar (y, E)))
    (hj : ∀ y ∈ C.V, ∀ c, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ C.ψ y c‖ + ∑ i, ‖fderiv ℝ (τ i) y c‖ +
        ∑ i, ‖fderiv ℝ (fun x ↦ σ i (x, v)) y c‖ ≤ ‖fderiv ℝ C.j y c‖)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ C.V ∧
      ∀ y ∈ W, ∀ c, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ C.ψ y c‖ + ∑ i, ‖fderiv ℝ (τ i) y c‖ +
        ∑ i, ‖fderiv ℝ (fun x ↦ σ i (x, v)) y c‖ ≤ ε * ‖fderiv ℝ C.j y c‖) :
  ∃ V ∈ C.T, IsOpen V ∧ ∃ (q : ℕ+) (R : ℝ), 1 ≤ R ∧
  ∃ (l : Point C.m → Point q) (d : Fin r → ℝ → ℝ),
  let j := C.j
  let v := fun i ↦ label (α i) (β i) (e i)
  let f := fun i ↦ kernel C (e i)
  let w := work f v
  let D := V ×ˢ Ioo (0 : ℝ) 1
  let T := V ×ˢ (univ : Set ℝ)
  ContDiffOn ℝ 2 j V ∧ Bornology.IsBounded (j '' V) ∧ C.S.DefMap V j ∧
  ContDiffOn ℝ 2 l V ∧ Bornology.IsBounded (l '' V) ∧ C.S.DefMap V l ∧
  ContinuousOn w T ∧ Bornology.IsBounded (w '' T) ∧
  (∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ V ∧ ∀ y ∈ W, ∀ c,
    ‖fderiv ℝ C.ψ y c‖ ≤ ε * ‖fderiv ℝ j y c‖) ∧
  (∀ i, ContDiffOn ℝ 2 (e i) D ∧ Cap.DefGraph C.S D (singletonCoord ∘ e i) ∧
    ContinuousOn (v i) T ∧ MapsTo (v i) T (Icc 0 1) ∧
    Cap.DefGraph C.S T (singletonCoord ∘ v i) ∧ Density C.S V M (f i) ∧
    ContinuousOn (d i) (Icc 0 1) ∧ MapsTo (d i) (Icc 0 1) (Icc 0 M) ∧
    MonotoneOn (d i) (Icc 0 1)) ∧
  (∀ i, ∀ y ∈ V, ∀ t ∈ Ioo 0 1, (y, e i (y, t)) ∈ C.E ∧
    0 < deriv (fun x ↦ e i (y, x)) t ∧ v i (y, e i (y, t)) = t) ∧
  (∀ i, ∀ y ∈ V, Monotone (fun E ↦ v i (y, E))) ∧
  (∀ y ∈ V, ({E | (y, E) ∈ C.E} \ ⋃ i, (fun t ↦ e i (y, t)) '' Ioo 0 1).encard ≤ k) ∧
  (∀ y ∈ V, ∀ i j', i < j' → ∀ t ∈ Ioo 0 1, ∀ t' ∈ Ioo 0 1, e i (y, t) < e j' (y, t')) ∧
  (∀ i, ∃ σ : Point C.m × ℝ → Point C.k, Cap.DefGraph C.S D σ ∧ ContDiffOn ℝ 2 σ D ∧
    MapsTo σ D C.K ∧ ∀ y ∈ V, ∀ t ∈ Ioo 0 1, σ (y, t) = C.σ (y, e i (y, t)) ∧
      ‖deriv (fun x ↦ σ (y, x)) t‖ ∈ Icc (f i (y, t)) (C.k.val * Metric.diam C.K)) ∧
  (∀ i, ∀ y ∈ V, ∀ t ∈ Ioo 0 1, ∀ E, E = e i (y, t) →
    deriv (fun x ↦ e i (y, x)) t = C.a y * f i (y, t) *
      √(‖C.Astar (y, E)‖^2 + C.a y ^ 2 *
        ‖fderiv ℝ j y (toEuclideanLin (C.G y)⁻¹ (C.qstar (y, E)))‖^2)) ∧
  (∀ y ∈ V, ∀ E, w (y, E) = ∑ i, primitive (f i) y (v i (y, E))) ∧
  (∀ i, Uniform C.T V (primitive (f i)) (d i)) ∧
  (∀ y ∈ V, ∀ a b : ℝ, a < b → w (y, a) ≤ w (y, b) ∧
    (({y} ×ˢ Ioo a b) ∩ C.E = ∅ → w (y, a) = w (y, b))) ∧
  (∀ W ∈ C.T, ∀ E : Point C.m → ℝ, C.S.DefScalar W E → W ⊆ V →
    ∃ b, FamilyLimit (n := 0) C.T W (fun y ↦ w (y, E y)) b) ∧
  (∀ W ∈ C.T, ∀ c : ℝ, 0 < c → ∀ g h : Point C.m → ℝ,
    C.S.DefScalar W g → C.S.DefScalar W h → W ⊆ V →
    (∀ y ∈ W, c ≤ w (y, h y) - w (y, g y)) →
    ∃ i, ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, ∃ A ∈ C.T, a < b ∧ A ⊆ W ∧
      (∀ y ∈ A, ∀ t ∈ Icc a b, e i (y, t) ∈ Ioo (g y) (h y)) ∧
      ∀ z ∈ C.visits A, ∀ t ∈ Icc a b, C.H z = e i (z.1, t) →
        contact C.toComparison (e i) z t ≤ -‖C.Astar (z.1, e i (z.1, t))‖^2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, t))‖^2 / 4 < 0) ∧
  (∀ a b : ℝ, a < b → ∀ γ, ProfileTrajectory C.DK C.Y C.Z V a b γ →
    w ((γ b).1, C.H (γ b)) - w ((γ a).1, C.H (γ a)) ≤
      -(1 / 16) * (∫ t in a..b, ‖deriv (Prod.snd ∘ γ) t‖) +
        R * (∫ t in a..b, ‖deriv (l ∘ Prod.fst ∘ γ) t‖)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ V ∧
    ∀ a b : ℝ, a < b → ∀ γ, ProfileTrajectory C.DK C.Y C.Z W a b γ →
      w ((γ b).1, C.H (γ b)) - w ((γ a).1, C.H (γ a)) ≤ ε := by
  have hM : 1 ≤ M := hm ▸ le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg)
  have hr (y) (h : y ∈ C.V) :=
    ranges (e := fun i t ↦ e i (y,t)) (hp _ h) (fun i ↦ (hb _ h i).2)
  have hc : ∀ i, ∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, (y, e i (y, v)) ∈ C.levelsV ∧
      ‖deriv (fun t ↦ σ i (y, t)) v‖ ≤ M ∧ Chain C.toProfile (e i) (σ i) y v (e i (y, v)) := by
    intro i y h v hv
    obtain ⟨_,hd',hch⟩ := hband i y h v hv
    rw [C.restrictedLevels]
    exact ⟨⟨(hr y h).1 i v hv,h,mem_univ _⟩,
      hd'.trans (hm.symm ▸ le_add_of_nonneg_left zero_le_one),hch⟩
  let f := fun i ↦ kernel C (e i)
  have hf (i) : Density C.S C.V M (f i) :=
    kernel_density C (he i) (hd i) (hval i) (hc i)
  let B := 4 * C.L * (1 + C.Λ)
  have hB : 1 ≤ B := (WorkSquare.constants C rfl).1
  obtain ⟨R,hR,Z,hZ,hsZ,hwork⟩ := work_square_original C B rfl
  obtain ⟨d,hd',V,hV,ho,hsub,p,L,b,hb'⟩ := primitive_rows C hM hZ hf
  have hs := hsub.trans hsZ
  have hvd := (C.family.members _ hV).2
  obtain ⟨q,l,_,hl,hlast⟩ := last_packet C (f := f) hV ho hs p L b hb'
  have hD (i) := And.intro (hd' i).2.1
    (And.intro (hd' i).2.2.2.1 (hd' i).2.2.2.2.2.1)
  let v := fun i ↦ label (α i) (β i) (e i)
  have hbV (i) (y) (h : y ∈ V) := hb y (hs h) i
  have hev (i) := (he i).mono
    (prod_mono_left (t := Ioo (0 : ℝ) 1) hs)
  have hdv (i) := restrict_graph C.m.pos one_pos hvd hs (hd i)
  have hv (i) : MapsTo (v i) (V ×ˢ univ) (Icc 0 1) ∧
      Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ v i) :=
    ⟨fun z h ↦ (label_active (hbV i _ h.1).2 _).1,
      label_def C.m.pos (C.S.defMap_subset C.m.pos one_pos (hab i).1 hvd hs)
        (C.S.defMap_subset C.m.pos one_pos (hab i).2 hvd hs) (hdv i) (hbV i)⟩
  have hv' (i) := And.intro (label_continuous (hev i).continuousOn (hbV i))
    (And.intro (hv i).1 (fun y h ↦ label_monotone (hbV i y h).1 (hbV i y h).2))
  have hw := work_data (v := v) (f := f) hM hv'
    (fun i ↦ (hD i).2.1.mono (prod_mono_left hs))
    (fun i y h ↦ (hd' i).2.2.2.2.1 y (hs h))
  have hcut (i) (y) (h : y ∈ V) (E : ℝ) (t) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    cuts (hbV i y h).1 (hbV i y h).2 E ht
  have hparts (ε) (hε : 0 < ε) :
      ∃ W ∈ C.T, W ⊆ C.V ∧ ∀ y ∈ W, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c,
      ‖fderiv ℝ C.ψ y c‖ ≤ ε * ‖fderiv ℝ C.j y c‖ ∧
      ∀ i, ‖fderiv ℝ C.ψ y c‖ + ‖fderiv ℝ (fun x ↦ σ i (x, t)) y c‖ ≤
        ε * ‖fderiv ℝ C.j y c‖ := by
    obtain ⟨W,hW,hsub',h⟩ := hsmall ε hε
    refine ⟨W,hW,hsub',?_⟩
    intro y hy t ht' c
    have h' := row_parts (norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (h _ hy c t ht')
    exact ⟨h'.1,h'.2.2⟩
  have hstrip (i) := contact_strip C hV hM (he i) (hσ i).1 (hd i) (hσ i).2.2
    (hc i) (fun ε hε ↦ by
      obtain ⟨W,hW,hsub',h⟩ := hparts ε hε
      exact ⟨W,hW,hsub',fun y hy t ht' c ↦ (h _ hy t ht' c).2 i⟩)
    (hf i) (hD i).1 (hD i).2.2
  refine ⟨V,hV,ho,q,R + 16 * (B + 1) + C.L + 3,by linarith only [hR,hB,C.constant],
    l,d,C.rows.1.mono hs,C.rows.2.1.subset (image_mono hs),
    C.S.defMap_subset C.m.pos C.n.pos C.rows.2.2.1 hvd hs,hl.2.2,hl.1,hl.2.1,
    hw.1,hw.2.2.1,?_,?_,?_,fun i ↦ (hv' i).2.2,fun y h ↦ (hr y (hs h)).2.2.1,
    fun y h ↦ (hr y (hs h)).2.2.2,?_,?_,fun _ _ _ ↦ rfl,?_,?_,?_,?_,?_,?_⟩
  · intro ε hε
    obtain ⟨W,hW,_,h⟩ := hparts ε hε
    exact ⟨V ∩ W,C.family.inter_mem hV hW,inter_subset_left,
      fun y hy c ↦ (h _ hy.2 (1/2) (by constructor <;> norm_num) c).1⟩
  · intro i
    exact ⟨hev i,hdv i,(hv' i).1,(hv i).1,(hv i).2,
      ⟨(hf i).1.mono (prod_mono_left hs),(hf i).2.1.mono_left (prod_mono_left hs),
        restrict_graph C.m.pos one_pos hvd hs (hf i).2.2⟩,
      (hd' i).2.1,(hd' i).2.2.1,(hd' i).1⟩
  · intro i y h t ht'
    obtain ⟨hm',hd'',hch⟩ := hc i y (hs h) t ht'
    exact ⟨(hr y (hs h)).1 i t ht',(positive C (hs h) hm' hch hd'').1,
      label_inverse (hbV i y h).2 ht'⟩
  · intro i
    refine ⟨σ i,restrict_graph C.m.pos C.k.pos hvd hs (hσ i).2.2,
      (hσ i).1.mono (prod_mono_left hs),(hσ i).2.1.mono_left (prod_mono_left hs),?_⟩
    intro y h t ht'
    obtain ⟨hm',hd'',hch⟩ := hc i y (hs h) t ht'
    exact ⟨(hband i y (hs h) t ht').1,(kernel_bounds C (hs h) hm' hch hd'').2.1,
      (hband i y (hs h) t ht').2.1⟩
  · rintro i y h t ht' _ rfl
    obtain ⟨hm',hd'',hch⟩ := hc i y (hs h) t ht'
    exact (kernel_bounds C (hs h) hm' hch hd'').2.2.2
  · intro i ε hε
    obtain ⟨W,hW,h⟩ := (hD i).2.2 ε hε
    exact ⟨W,hW,fun y hy ↦ h y (hs hy)⟩
  · intro y h a b' hab'
    exact ⟨hw.2.2.2 y h hab'.le,fun hgap ↦
      work_gap hab' hgap (hb _ (hs h)) (hr y (hs h)).1 f⟩
  · intro W hW E hE hsub'
    obtain ⟨η,_,_,_,hlim⟩ := section_limit C hW hsub' hE hv hD
    exact ⟨_,hlim⟩
  · intro W hW c hc' g' h' hg' hh' hsub' hgain
    exact between_sections C hW hsub' hv hD (fun i ↦ (hd' i).1) hcut hstrip hg' hh' hc' hgain
  · intro s t hst γ hγ
    refine trajectory_cost C hV hs hM hp hb ha he hc hg ht hj hf ho hl.2.2
      (fun i y h c ↦ ((hb' i).2.2 y h c).1) hlast hR hB ?_ hst hγ
    intro z hz
    obtain ⟨h₁,h₂,_,h₃⟩ := hwork z (visit_mono C hZ hsub hz) _ rfl
    exact ⟨h₁,h₂,h₃⟩
  · exact no_up C hV ho hM hev (fun i ↦ (hv i).1) hcut hD
      (fun i ↦ (hd' i).2.2.2.2.2.2) hstrip

#print axioms finish

end DefinableGradient.Levels.WorkOrder
