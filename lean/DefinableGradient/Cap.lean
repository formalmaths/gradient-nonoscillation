module

public import DefinableGradient.Family
import Mathlib.Tactic.Linarith

/-!
# Endpoint extension and sign tests on a cap

Statements of Lemmas 5.3 and 5.16, and estimates in their proofs. A pair
consisting of a base point and a scalar is concatenated for graph definability.
-/

@[expose] public section
noncomputable section
open Set WithLp Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.Cap

/-- Lemmas 5.3 and 5.16, product chart for the last scalar coordinate. -/
def pair {n : ℕ} (z : Point n × ℝ) := concatenate z.1 (singletonCoord z.2)

/-- Lemmas 5.3 and 5.16, Definition 1.5 in product coordinates. -/
def DefGraph {n l : ℕ} (S : OMinimal) (D : Set (Point n × ℝ))
    (G : Point n × ℝ → Point l) : Prop :=
  S.DefSet ((fun z ↦ concatenate (pair z) (G z)) '' D)

/-- Lemma 5.3 (lem:cap-extension). Zero upper limits of norms are written as
convergence to zero within the displayed domains; see `cap_extension_original`. -/
def CapExtensionStatement : Prop :=
  ∀ (S : OMinimal) (j l : ℕ+) (O : Set (Point j)), IsOpen O → S.DefSet O →
  ∀ b : ℝ, 0 < b → ∀ w : ℝ, w = 0 ∨ w = b →
  let D := O ×ˢ Ioo 0 b
  ∀ G : Point j × ℝ → Point l, ContDiffOn ℝ 1 G D → Bornology.IsBounded (G '' D) →
  DefGraph S D G →
  ∃ W ⊆ O, IsOpen W ∧ S.DefSet W ∧ ∃ L : Point j → Point l, S.DefMap W L ∧
    ContDiffOn ℝ 2 L W ∧ dimension (O \ W) < (j.val : EReal) ∧
    ∀ y ∈ W, Tendsto (fun z ↦ ‖G z - L y‖) (𝓝[D] (y, w)) (𝓝 0) ∧
      Tendsto (fun s ↦ ‖fderiv ℝ (fun u ↦ G (u,s)) y - fderiv ℝ L y‖)
        (𝓝[Ioo 0 b] w) (𝓝 0)

/-- Lemma 5.16, flattened matrix coordinates in the order of Definition 1.5. -/
def matrixCoords {n : ℕ} (A : Mat n) : Point (n*n) :=
  toLp 2 (fun i ↦ A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- Lemma 5.16, row-by-matrix multiplication using real vectors for rows. -/
def residual {n : ℕ} (B : Mat n) (μ v : Point n) : Point n :=
  toLp 2 (v.ofLp ᵥ* B - μ.ofLp)

/-- Lemma 5.16 (lem:cap-hessian), all hypotheses through eq:cap-sign-test. -/
structure SignData (S : OMinimal) (n : ℕ+) (ρ Y θ : ℝ) (U : Set (Point n))
    (𝓣 : Set (Set (Point n))) (O : Set (Point n)) (D : Set (Point n × ℝ))
    (G : Point n → Mat n) (B : Point n × ℝ → Mat n)
    (μ : Point n × ℝ → Point n) (ν : Point n × ℝ → ℝ)
    (N N' : Point n → Point n → ℝ) (Θ : Point n × ℝ → Point n → ℝ)
    (V : ℝ → Point n → Set ℝ) : Prop where
  radius : 0 < ρ
  bound : 0 < Y
  threshold : 0 < θ
  small : Y * θ < 1
  family : CompleteOpenFamily S U 𝓣
  mem : O ∈ 𝓣
  openO : IsOpen O
  domain : D = O ×ˢ Ioo 0 ρ
  continuousG : ContinuousOn G O
  continuousB : ContinuousOn B D
  continuousMu : ContinuousOn μ D
  continuousNu : ContinuousOn ν D
  definableG : S.DefMatrix O G
  definableB : DefGraph S D (matrixCoords ∘ B)
  definableMu : DefGraph S D μ
  definableNu : DefGraph S D (singletonCoord ∘ ν)
  metric : MetricValues O G
  symm : ∀ z ∈ D, Symmetric (B z)
  norm : ∀ y ∈ O, ∀ v : Point n, N y v = √(v.ofLp ⬝ᵥ (G y *ᵥ v.ofLp))
  dual : ∀ y ∈ O, ∀ w : Point n, N' y w = √(w.ofLp ⬝ᵥ ((G y)⁻¹ *ᵥ w.ofLp))
  theta : ∀ z ∈ D, ∀ v : Point n, Θ z v = (μ z).ofLp ⬝ᵥ v.ofLp - ν z
  test : ∀ y ∈ O, ∀ e : ℝ, IsSign e → V e y =
    {s ∈ Ioo 0 ρ | ∃ v, N y v < Y ∧ 0 < e * Θ (y, s) v ∧
      N' y (residual (B (y, s)) (μ (y, s)) v) < θ * |Θ (y, s) v|}

/-- Lemma 5.16 (lem:cap-hessian). All three conclusions of `cap_hessian_original`. -/
def CapHessianStatement : Prop :=
  ∀ (S : OMinimal) (n : ℕ+) (ρ Y θ : ℝ) U 𝓣 O D G B μ ν N N' Θ V,
  SignData S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V →
    (∀ y ∈ O, ∀ e : ℝ, IsSign e → IsOpen (V e y) ∧ S.DefSet (singletonCoord '' V e y)) ∧
    (∀ y ∈ O, V 1 y ∩ V (-1) y = ∅) ∧
    ∃ W ∈ 𝓣, IsOpen W ∧ W ⊆ O ∧ ∃ (r : ℕ) (α : Point n → Point r),
      S.DefMap W α ∧ ContDiffOn ℝ 2 α W ∧
      ∀ y ∈ W, (∀ i, α y i ∈ Ioo 0 ρ) ∧
        frontier (V 1 y) ∩ Ioo 0 ρ = Set.range (α y).ofLp ∧ StrictMono (α y).ofLp

/-- Lemma 5.16 (eq:cap-sign-difference). Cauchy–Schwarz in the metric and dual metric. -/
theorem dual_bound {n : ℕ} (G : Mat n) (hG : G.PosDef) (x y : Point n) :
    |x.ofLp ⬝ᵥ y.ofLp| ≤ √(x.ofLp ⬝ᵥ (G⁻¹ *ᵥ x.ofLp)) * √(y.ofLp ⬝ᵥ (G *ᵥ y.ofLp)) := by
  have h := hG.star_dotProduct_mulVec_mul_le y.ofLp (G⁻¹ *ᵥ x.ofLp)
  have hi : G *ᵥ (G⁻¹ *ᵥ x.ofLp) = x.ofLp := by
    rw [mulVec_mulVec, mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), one_mulVec]
  simp only [star_trivial, hi] at h
  rw [dotProduct_comm y.ofLp x.ofLp, dotProduct_comm (G⁻¹ *ᵥ x.ofLp) x.ofLp,
    mul_comm (y.ofLp ⬝ᵥ (G *ᵥ y.ofLp))] at h
  have hx := hG.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial] at hx
  rw [← Real.sqrt_mul hx, ← Real.sqrt_sq_eq_abs, pow_two]
  exact Real.sqrt_le_sqrt h

variable {S : OMinimal} {n : ℕ+} {ρ Y θ : ℝ} {U 𝓣 O D G B μ ν N N' Θ V}
  (H : SignData S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V)

include H

/-- Lemma 5.16 (eq:cap-sign-difference), cancellation of the symmetric terms. -/
theorem sign_difference {y : Point n} {s : ℝ} (hd : (y, s) ∈ D) (v w : Point n) :
    let R := residual (B (y, s)) (μ (y, s))
    |Θ (y, s) v - Θ (y, s) w| ≤ N' y (R v) * N y w + N' y (R w) * N y v := by
  intro R
  have hy : y ∈ O := (show (y, s) ∈ O ×ˢ Ioo 0 ρ by rwa [← H.domain]).1
  have symm : v.ofLp ᵥ* B (y, s) ⬝ᵥ w.ofLp = w.ofLp ᵥ* B (y, s) ⬝ᵥ v.ofLp := by
    rw [← dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, ← H.symm _ hd]
  have he : Θ (y, s) v - Θ (y, s) w =
      (R v).ofLp ⬝ᵥ w.ofLp - (R w).ofLp ⬝ᵥ v.ofLp := by
    rw [H.theta _ hd, H.theta _ hd]
    simp only [R, residual, ofLp_toLp, sub_dotProduct, symm]
    ring
  rw [he, H.dual _ hy, H.dual _ hy, H.norm _ hy, H.norm _ hy]
  exact (abs_sub _ _).trans (add_le_add
    (dual_bound _ (H.metric _ hy).2 _ _) (dual_bound _ (H.metric _ hy).2 _ _))

/-- Lemma 5.16(ii) (lem:cap-hessian), the two tests are disjoint. -/
theorem sign_disjoint (y : Point n) (hy : y ∈ O) : V 1 y ∩ V (-1) y = ∅ := by
  rw [H.test y hy 1 (Or.inr rfl), H.test y hy (-1) (Or.inl rfl)]
  apply eq_empty_of_forall_notMem
  rintro s ⟨⟨hs,v,hv,hp,hv'⟩,_,w,hw,hm,hw'⟩
  rw [one_mul] at hp
  rw [neg_one_mul, neg_pos] at hm
  have hd : (y, s) ∈ D := H.domain.symm ▸ (show (y, s) ∈ O ×ˢ Ioo 0 ρ from ⟨hy,hs⟩)
  let R := residual (B (y, s)) (μ (y, s))
  have hn (a : Point n) : 0 ≤ N' y (R a) := by rw [H.dual y hy]; exact Real.sqrt_nonneg _
  have cost (u v : Point n) (hv : N y v < Y) (hΘ : Θ (y, s) u ≠ 0)
      (hu : N' y (R u) < θ * |Θ (y, s) u|) : N' y (R u) * N y v < |Θ (y, s) u| := by
    calc
      _ ≤ N' y (R u) * Y := mul_le_mul_of_nonneg_left hv.le (hn _)
      _ < θ * |Θ (y, s) u| * Y := mul_lt_mul_of_pos_right hu H.bound
      _ = (Y * θ) * |Θ (y, s) u| := by ring
      _ < _ := mul_lt_of_lt_one_left (abs_pos.mpr hΘ) H.small
  have hc := (sign_difference H hd v w).trans_lt
    (add_lt_add (cost v w hw hp.ne' hv') (cost w v hv hm.ne hw'))
  rw [abs_of_pos (sub_pos.mpr (hm.trans hp)), abs_of_pos hp, abs_of_neg hm] at hc
  linarith


/-- 5.16 (lem:cap-hessian).
Lemma 5.16(i) (it:cap-open), the openness part. A witness remains a witness
on a neighborhood because all the inequalities are strict. -/
theorem sign_open (y : Point n) (hy : y ∈ O) (e : ℝ) (he : IsSign e) :
    IsOpen (V e y) := by
  rw [H.test y hy e he, isOpen_iff_mem_nhds]
  rintro s ⟨hs,v,hv,hp,hr⟩
  have hd : D ∈ 𝓝 (y, s) := by
    rw [H.domain]
    exact (H.openO.prod isOpen_Ioo).mem_nhds ⟨hy,hs⟩
  have hpair : ContinuousAt (fun t ↦ (y,t)) s := by fun_prop
  have hcB : ContinuousAt (fun t ↦ B (y,t)) s := (H.continuousB.continuousAt hd).comp hpair
  have hcμ : ContinuousAt (fun t ↦ μ (y,t)) s := (H.continuousMu.continuousAt hd).comp hpair
  have hcν : ContinuousAt (fun t ↦ ν (y,t)) s := (H.continuousNu.continuousAt hd).comp hpair
  have hcΘ : ContinuousAt (fun t ↦ Θ (y,t) v) s := by
    have h : ContinuousAt (fun t ↦ (μ (y,t)).ofLp ⬝ᵥ v.ofLp - ν (y,t)) s := by
      have hd : Continuous (fun a : Point n ↦ a.ofLp ⬝ᵥ v.ofLp) :=
        (PiLp.continuous_ofLp _ _).dotProduct continuous_const
      exact (hd.continuousAt.comp hcμ).sub hcν
    apply h.congr
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (H.theta (y,t) (by rw [H.domain]; exact ⟨hy,ht⟩) v).symm
  have hcR : ContinuousAt (fun t ↦ N' y (residual (B (y,t)) (μ (y,t)) v)) s := by
    let r := fun z : Mat n × Point n ↦ (v.ofLp ᵥ* z.1 - z.2.ofLp)
    have hc : Continuous r :=
      (continuous_const.matrix_vecMul continuous_fst).sub
        ((PiLp.continuous_ofLp _ _).comp continuous_snd)
    have hj : Continuous (fun z ↦ √(r z ⬝ᵥ ((G y)⁻¹ *ᵥ r z))) :=
      (hc.dotProduct (continuous_const.matrix_mulVec hc)).sqrt
    simp only [H.dual y hy]
    have hh := hj.continuousAt.comp (hcB.prodMk hcμ)
    simpa only [Function.comp_def,r,residual,ofLp_toLp] using hh
  have hpc := (continuousAt_const (y := e)).mul hcΘ
  have hrc := (continuousAt_const (y := θ)).mul hcΘ.abs
  filter_upwards [isOpen_Ioo.mem_nhds hs, hpc.tendsto.eventually_const_lt hp,
    hcR.tendsto.eventually_lt hrc.tendsto hr] with t ht ht' ht''
  exact ⟨ht,v,hv,ht',ht''⟩

omit H

/-- 5.3 (lem:cap-extension).
Lemma 5.3 (eq:cap-vanishing). Once the paper has made the oscillation,
pointwise limit and positive threshold continuous, its oscillation must vanish.
The filter is the joint approach to the label endpoint through the domain. -/
theorem cap_vanishing {j l : ℕ} {b w : ℝ} {O : Set (Point j)}
    {G : Point j × ℝ → Point l} {A : Point j → Point l} {Δ τ : Point j → ℝ}
    {y : Point j} (hA : ContinuousAt A y) (hΔ : ContinuousAt Δ y)
    (hτ : ContinuousAt τ y) (hτpos : 0 < τ y) (hn : 0 ≤ Δ y)
    (hd : Δ y = limsup (fun z ↦ ‖G z - A y‖) (𝓝[O ×ˢ Ioo 0 b] (y, w)))
    (hu : ∀ z ∈ O ×ˢ Ioo 0 b, 0 < Δ z.1 → |z.2 - w| < τ z.1 →
      2 * ‖G z - A z.1‖ < Δ z.1)
    [NeBot (𝓝[O ×ˢ Ioo 0 b] (y, w))] : Δ y = 0 := by
  by_contra hne
  have hp := lt_of_le_of_ne hn (Ne.symm hne)
  let F := 𝓝[O ×ˢ Ioo 0 b] (y, w)
  have hfst : Tendsto Prod.fst F (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto Prod.snd F (𝓝 w) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΔ' : Tendsto (fun z ↦ Δ z.1) F (𝓝 (Δ y)) := hΔ.tendsto.comp hfst
  have hτ' : Tendsto (fun z ↦ τ z.1) F (𝓝 (τ y)) := hτ.tendsto.comp hfst
  have hdist : Tendsto (fun z ↦ |z.2 - w|) F (𝓝 0) := by
    simpa using (hsnd.sub_const w).abs
  have ha : Tendsto (fun z ↦ ‖A z.1 - A y‖) F (𝓝 0) := by
    simpa [Function.comp_def] using ((hA.tendsto.comp hfst).sub_const (A y)).norm
  have hb : Tendsto (fun z ↦ Δ z.1 / 2 + ‖A z.1 - A y‖) F (𝓝 (Δ y / 2)) := by
    simpa using (hΔ'.div_const 2).add ha
  have hbound : ∀ᶠ z in F, ‖G z - A y‖ ≤ Δ z.1 / 2 + ‖A z.1 - A y‖ := by
    filter_upwards [self_mem_nhdsWithin, hΔ'.eventually_const_lt hp,
      hdist.eventually_lt hτ' hτpos] with z hz hzΔ hzτ
    exact (norm_sub_le_norm_sub_add_norm_sub (G z) (A z.1) (A y)).trans
      (add_le_add_left (by linarith [hu z hz hzΔ hzτ]) _)
  have h := limsup_le_limsup hbound (isCoboundedUnder_le_of_le F (fun _ ↦ norm_nonneg _))
    hb.isBoundedUnder_le
  rw [hb.limsup_eq, ← hd] at h
  linarith

#print axioms pair
#print axioms DefGraph
#print axioms CapExtensionStatement
#print axioms matrixCoords
#print axioms residual
#print axioms SignData
#print axioms CapHessianStatement
#print axioms dual_bound
#print axioms sign_difference
#print axioms sign_disjoint
#print axioms sign_open
#print axioms cap_vanishing

end DefinableGradient.Cap
