module

public import DefinableGradient.EuclideanEnd
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local definability at an oriented end

Corollary 1.2 (cor:locally-definable).
The reduction takes Lemma 7.2 and Theorem 1.1 as explicit hypotheses.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient

variable {n : ℕ+} {I : Set ℝ} {s z : ℝ} {S : OMinimal}
    {U V A : Set (Point n)} {F : Point n → ℝ} {θ : ℝ → Point n}

/-- Corollary 1.2 (cor:locally-definable). Equation eq:local-balls, all three definability
requirements. -/
structure LocalPatch (S : OMinimal) (U : Set (Point n)) (F : Point n → ℝ)
    (A V : Set (Point n)) : Prop where
  isOpen : IsOpen V
  subset : V ⊆ U
  domain : S.DefSet V
  energy : S.DefScalar V F
  target : S.DefSet (A ∩ V)

/-- Corollary 1.2 (cor:locally-definable). A ball can cut a graph in its domain coordinates,
without any definability assumption on the ambient extension of the function. -/
theorem OMinimal.restrictBall (S : OMinimal) (hf : S.DefScalar V F)
    (q : Point n) {r : ℝ} (hr : 0 < r) :
    S.DefScalar (V ∩ Metric.ball q r) F := by
  let p : MvPolynomial (Fin (n.val + 1)) ℝ :=
    ∑ i, (MvPolynomial.X (i.castAdd 1) - MvPolynomial.C (q i)) ^ 2
  let B := {w : Point (n.val + 1) | MvPolynomial.eval w.ofLp p ∈ Iio (r ^ 2)}
  let G := fun x ↦ concatenate x (singletonCoord (F x))
  have h (x : Point n) : G x ∈ B ↔ x ∈ Metric.ball q r := by
    change MvPolynomial.eval (Fin.append x.ofLp (singletonCoord (F x)).ofLp) p < r ^ 2 ↔ _
    rw [Metric.mem_ball, dist_eq_norm, vector_norm_eq, Real.sqrt_lt' hr]
    simp [p, map_sum, Fin.append_left]
  have he : G '' (V ∩ Metric.ball q r) = G '' V ∩ B := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (h x).mpr hb⟩
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      exact ⟨x, ⟨hx, (h x).mp hb⟩, rfl⟩
  change S.DefSet (G '' (V ∩ Metric.ball q r))
  have hn := Nat.succ_pos n.val
  rw [he, S.defSet_pos hn]
  exact (S.boolean hn ((S.defSet_pos hn _).mp hf) (S.polynomial hn p _ (convex_Iio _))).1

/-- Corollary 1.2 (cor:locally-definable). The open ball is definable by one polynomial test. -/
theorem OMinimal.defBall (S : OMinimal) (q : Point n) {r : ℝ} (hr : 0 < r) :
    S.DefSet (Metric.ball q r) := by
  let p : MvPolynomial (Fin n) ℝ := ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) ^ 2
  have he : {x : Point n | MvPolynomial.eval x.ofLp p ∈ Iio (r ^ 2)} = Metric.ball q r := by
    ext x
    rw [Metric.mem_ball, dist_eq_norm, vector_norm_eq, Real.sqrt_lt' hr]
    simp [p, map_sum]
  rw [← he]
  exact (S.defSet_pos n.pos _).mpr (S.polynomial n.pos p _ (convex_Iio _))

/-- Corollary 1.2 (cor:locally-definable). The family in eq:local-balls covers U. -/
theorem local_balls (ho : IsOpen U) (hf : S.LocalMap U (singletonCoord ∘ F))
    (ha : S.LocalSet U A) {q : Point n} (hq : q ∈ U) :
    ∃ r : ℝ, 0 < r ∧ LocalPatch S U F A (Metric.ball q r) := by
  obtain ⟨u, hu, hu'⟩ := Metric.isOpen_iff.mp ho q hq
  obtain ⟨v, hv, hv'⟩ := hf q hq
  obtain ⟨w, hw, hw'⟩ := ha q hq
  let r := min u (min v w)
  have hr : 0 < r := lt_min hu (lt_min hv hw)
  have hru : Metric.ball q r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hu'
  have hrv : Metric.ball q r ⊆ Metric.ball q v :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrw : Metric.ball q r ⊆ Metric.ball q w :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hb := S.defBall q hr
  refine ⟨r, hr, Metric.isOpen_ball, hru, hb, ?_, ?_⟩
  · have hg := S.restrictBall (F := F) hv' q hr
    rwa [inter_eq_self_of_subset_right (subset_inter hru hrv)] at hg
  · have hd := (S.defSet_pos n.pos _).mpr (S.boolean n.pos
      ((S.defSet_pos n.pos _).mp hw') ((S.defSet_pos n.pos _).mp hb)).1
    rwa [inter_assoc, inter_eq_self_of_subset_right hrw] at hd

/-- Corollary 1.2 (cor:locally-definable). The finite union argument uses the union of the graphs
and the union of the target restrictions. -/
theorem LocalPatch.finite_union {B : Set (Set (Point n))} (hb : B.Finite)
    (h : ∀ V ∈ B, LocalPatch S U F A V) : LocalPatch S U F A (⋃₀ B) := by
  have hempty (d : ℕ) : S.DefSet (∅ : Set (Point d)) := by
    have hd := Minimum.Test.true_test S d
    simpa [Minimum.Test] using hd.neg
  have hunion {d : ℕ} {P Q : Set (Point d)} (hp : S.DefSet P) (hq : S.DefSet Q) :
      S.DefSet (P ∪ Q) := Minimum.Test.disj (P := (· ∈ P)) (Q := (· ∈ Q)) hp hq
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    refine ⟨isOpen_empty, empty_subset _, hempty _, ?_, ?_⟩
    · rw [OMinimal.DefScalar, OMinimal.DefMap, image_empty]
      exact hempty _
    · rw [inter_empty]
      exact hempty _
  | @insert V B _ _ ih =>
    have hv := h V (mem_insert _ _)
    have hb' := ih (fun W hw ↦ h W (mem_insert_of_mem _ hw))
    rw [sUnion_insert]
    refine ⟨hv.isOpen.union hb'.isOpen, union_subset hv.subset hb'.subset,
      hunion hv.domain hb'.domain, ?_, ?_⟩
    · rw [OMinimal.DefScalar, OMinimal.DefMap, image_union]
      exact hunion hv.energy hb'.energy
    · rw [inter_union_distrib_left]
      exact hunion hv.target hb'.target

/-- Corollary 1.2 (cor:locally-definable). The compact set K is contained in one definable open
union W. -/
theorem local_cover (ho : IsOpen U) (hf : S.LocalMap U (singletonCoord ∘ F))
    (ha : S.LocalSet U A) {K : Set (Point n)} (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ W, LocalPatch S U F A W ∧ K ⊆ W := by
  let B := {V | LocalPatch S U F A V}
  have hc : K ⊆ ⋃₀ B := by
    intro q hq
    obtain ⟨r, hr, h⟩ := local_balls ho hf ha (hku hq)
    exact mem_sUnion.mpr ⟨_, h, Metric.mem_ball_self hr⟩
  rw [sUnion_eq_biUnion] at hc
  obtain ⟨b, hb, hfin, hs⟩ := hk.elim_finite_subcover_image
    (b := B) (c := id) (fun _ h ↦ h.isOpen) hc
  exact ⟨⋃₀ b, LocalPatch.finite_union hfin (fun _ h ↦ hb h), by rwa [sUnion_eq_biUnion]⟩

#print axioms LocalPatch
#print axioms OMinimal.restrictBall
#print axioms OMinimal.defBall
#print axioms local_balls
#print axioms LocalPatch.finite_union
#print axioms local_cover


/-- Corollary 1.2 (cor:locally-definable). The definability of G = -zF follows by multiplying the
last coordinate of a graph by a constant and projecting out the original graph. -/
theorem OMinimal.defScaled (S : OMinimal) (hf : S.DefScalar V F) (c : ℝ) :
    S.DefScalar V (fun x ↦ c * F x) := by
  let d := n.val + 1
  let G := (fun x ↦ concatenate x (singletonCoord (F x))) '' V
  let B := Set.image2 concatenate (univ : Set (Point d)) G
  let l := fun i : Fin n ↦ (i.castAdd 1).castAdd d
  let r := fun i : Fin n ↦ (i.castAdd 1).natAdd d
  let j := (0 : Fin 1).natAdd n.val
  let p : MvPolynomial (Fin (d + d)) ℝ :=
    MvPolynomial.X (j.castAdd d) - MvPolynomial.C c * MvPolynomial.X (j.natAdd d)
  let P := fun w : Point (d + d) ↦ Minimum.Test.vec l w = Minimum.Test.vec r w ∧
    MvPolynomial.eval w.ofLp p ∈ ({0} : Set ℝ)
  let A := {w ∈ B | P w}
  have hd := Nat.succ_pos n.val
  have hd' := Nat.add_pos_left hd d
  have hu : S.DefSet (univ : Set (Point d)) := Minimum.Test.true_test S d
  have hb : Minimum.Test S (fun w ↦ w ∈ B) := (S.defSet_pos hd' _).mpr
    (S.product hd hd ((S.defSet_pos hd _).mp hu) ((S.defSet_pos hd _).mp hf))
  have hpoly : Minimum.Test S (fun w : Point (d + d) ↦
      MvPolynomial.eval w.ofLp p ∈ ({0} : Set ℝ)) := (S.defSet_pos hd' _).mpr
        (S.polynomial hd' p _ (convex_singleton _))
  have ha : S.DefSet A := hb.conj ((Minimum.Test.same S l r).conj hpoly)
  have hp (v : Point d) (x : Point n) :
      P (concatenate v (concatenate x (singletonCoord (F x)))) ↔
        v = concatenate x (singletonCoord (c * F x)) := by
    simp only [P, p, l, r, j, Minimum.Test.vec, concatenate, singletonCoord, WithLp.ofLp_toLp,
      map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.append_left,
      Fin.append_right, mem_singleton_iff, sub_eq_zero, WithLp.toLp_ofLp]
    constructor
    · rintro ⟨he, hv⟩
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro k
        change v (k.castAdd 1) = Fin.append x.ofLp (fun _ : Fin 1 ↦ c * F x) (k.castAdd 1)
        rw [Fin.append_left]
        exact congrArg (fun y : Point n ↦ y k) he
      · intro k
        change v (k.natAdd n.val) = Fin.append x.ofLp (fun _ : Fin 1 ↦ c * F x) (k.natAdd n.val)
        rw [Fin.append_right, Fin.fin_one_eq_zero k]
        exact hv
    · rintro rfl
      simp only [Fin.append_left, Fin.append_right, WithLp.toLp_ofLp, and_self]
  have he : fstCoord d d '' A = (fun x ↦ concatenate x (singletonCoord (c * F x))) '' V := by
    ext w
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      obtain ⟨v, _, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_image2.mp hy
      rw [fstCoord_concat]
      exact ⟨x, hx, ((hp v x).mp hy').symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨mem_image2.mpr ⟨_, mem_univ _, _, ⟨x, hx, rfl⟩, rfl⟩,
        (hp _ x).mpr rfl⟩, fstCoord_concat _ _⟩
  change S.DefSet ((fun x ↦ concatenate x (singletonCoord (c * F x))) '' V)
  rw [← he]
  exact S.project ha

#print axioms OMinimal.defScaled


/-- Corollary 1.2 (cor:locally-definable). The oriented open interval zJ, expressed as the inverse
image by the involution t ↦ zt. -/
def orientedInterior (I : Set ℝ) (z : ℝ) : Set ℝ := {r | z * r ∈ interior I}

/-- Corollary 1.2 (cor:locally-definable). The chosen sign is an involution. -/
theorem sign_twice (hz : IsSign z) (t : ℝ) : z * (z * t) = t := by
  rcases hz with rfl | rfl <;> simp

/-- Corollary 1.2 (cor:locally-definable). Openness of the oriented interval. -/
theorem orientedInterior_open (I : Set ℝ) (z : ℝ) : IsOpen (orientedInterior I z) :=
  isOpen_interior.preimage (continuous_const.mul continuous_id)

/-- Corollary 1.2 (cor:locally-definable). Equation eq:local-sign, using the identity metric and
unit clock. -/
theorem local_sign (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hc : ContDiffOn ℝ 1 θ I) (hu : MapsTo θ I U)
    (hd : ∀ t ∈ I, HasDerivWithinAt θ (gradient F (θ t)) I t) :
    OpenClockFlow (orientedInterior I z) U (fun x ↦ -z * F x)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun r ↦ θ (z * r)) := by
  have hmap : MapsTo (fun r ↦ z * r) (orientedInterior I z) I :=
    fun _ hr ↦ interior_subset (show _ ∈ interior I from hr)
  have hcv : Convex ℝ (orientedInterior I z) :=
    hi.interior.linear_preimage (LinearMap.mul ℝ ℝ z)
  refine ⟨⟨z * s, show z * (z * s) ∈ interior I by rwa [sign_twice hz]⟩,
    orientedInterior_open _ _, hcv.ordConnected, continuousOn_const, fun _ _ ↦ one_pos,
    hc.comp (contDiffOn_id.const_smul z) hmap, hu.comp hmap, ?_⟩
  intro r hr
  have hr' : z * r ∈ interior I := hr
  have hder := (hd _ (hmap hr)).hasDerivAt (mem_interior_iff_mem_nhds.mp hr')
  have hf : HasDerivAt (fun t ↦ z * t) z r := by
    rcases hz with rfl | rfl
    · simpa only [neg_one_mul] using hasDerivAt_neg r
    · simpa only [one_mul] using hasDerivAt_id' r
  have hchain := hder.scomp r hf
  have hgrad : gradient (fun x ↦ -z * F x) (θ (z * r)) = (-z) • gradient F (θ (z * r)) := by
    rcases hz with rfl | rfl
    · simp
    · have hneg : gradient (-F) = -gradient F := by
        funext x
        simp only [gradient, fderiv_neg, map_neg, Pi.neg_apply]
      simp only [neg_one_mul, neg_smul, one_smul]
      exact congrFun hneg _
  rw [metricGradient, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, hgrad, neg_one_smul, neg_smul, neg_neg]
  exact hchain

/-- Corollary 1.2 (cor:locally-definable). The lower limit hypothesis transports to the right end
of zJ. -/
theorem local_lower_limit (hz : IsSign z) {a : Point n}
    (hl : LowerLimitZero I z (fun t ↦ ‖θ t - a‖)) :
    LowerLimitZero (orientedInterior I z) 1 (fun r ↦ ‖θ (z * r) - a‖) := by
  have ho := orientedInterior_open I z
  intro δ hδ r hr
  rw [ho.interior_eq] at hr
  obtain ⟨t, ht, ht', hv⟩ := hl δ hδ (z * r) hr
  rw [mul_sub, sign_twice hz] at ht'
  refine ⟨z * t, ?_, by rwa [one_mul], ?_⟩
  · rw [ho.interior_eq]
    change z * (z * t) ∈ interior I
    rwa [sign_twice hz]
  · change ‖θ (z * (z * t)) - a‖ < δ
    rwa [sign_twice hz]

/-- Corollary 1.2 (cor:locally-definable), eq:local-limits. Lemma 7.2
(lem:open-cluster) upgrades the lower limit to a limit on the chosen side. -/
theorem local_limits (h : OpenClusterStatement) (ho : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a : Point n} {R : ℝ} (hR : 0 < R)
    (hb : LocalPatch S U F A (Metric.ball a R))
    (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hc : ContDiffOn ℝ 1 θ I) (hu : MapsTo θ I U)
    (hd : ∀ t ∈ I, HasDerivWithinAt θ (gradient F (θ t)) I t)
    (hl : LowerLimitZero I z (fun t ↦ ‖θ t - a‖)) :
    RightLimitZero (orientedInterior I z) (fun r ↦ ‖θ (z * r) - a‖) := by
  refine h S n a R 2 hR (by norm_num) U ho (fun x ↦ -z * F x) (hF.const_smul (-z))
    ?_ ?_ (fun _ ↦ 1) (fun _ _ ↦ ⟨Matrix.transpose_one.symm, Matrix.PosDef.one⟩)
    ?_ _ _ _ (local_sign hi hs hz hc hu hd) (local_lower_limit hz hl)
  · rw [inter_eq_self_of_subset_right hb.subset]
    exact hb.domain
  · rw [inter_eq_self_of_subset_right hb.subset]
    exact S.defScaled hb.energy _
  · intro y _
    norm_num

#print axioms orientedInterior
#print axioms sign_twice
#print axioms orientedInterior_open
#print axioms local_sign
#print axioms local_lower_limit
#print axioms local_limits


/-- Corollary 1.2 (cor:locally-definable), compactness of K. A terminal point in I
already gives a compact time interval. At any missing end, including infinity,
use the limit to put the tail inside a closed ball contained in U. -/
theorem local_image_closure (ho : IsOpen U) {a : Point n} (ha : a ∈ U)
    (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z)
    (hc : ContinuousOn θ I) (hu : MapsTo θ I U)
    (hl : RightLimitZero (orientedInterior I z) (fun r ↦ ‖θ (z * r) - a‖)) :
    let L := I ∩ {t | 0 ≤ z * (t - s)}
    IsCompact (closure (θ '' L)) ∧ closure (θ '' L) ⊆ U := by
  intro L
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  have hs' := interior_subset hs
  have htail : ∃ u ∈ I, ∀ t ∈ L, z * u < z * t → θ t ∈ Metric.closedBall a δ := by
    by_cases hli : L ⊆ interior I
    · obtain ⟨r, hr, h⟩ := hl δ hδ
      refine ⟨z * r, interior_subset (show z * r ∈ interior I from hr), ?_⟩
      intro t ht hlt
      rw [sign_twice hz] at hlt
      have ht' : z * t ∈ orientedInterior I z := by
        change z * (z * t) ∈ interior I
        rw [sign_twice hz]
        exact hli ht
      have hb : ‖θ (z * (z * t)) - a‖ < δ := h (z * t) ht' hlt
      rw [sign_twice hz] at hb
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hb.le
    · obtain ⟨u, hu', hnot⟩ := not_subset.mp hli
      refine ⟨u, hu'.1, ?_⟩
      intro t ht hlt
      exfalso
      apply hnot
      have hsu : 0 < z * (u - s) := by
        refine lt_of_le_of_ne hu'.2 ?_
        intro he
        have heq : u = s := by rcases hz with rfl | rfl <;> linarith
        exact hnot (heq.symm ▸ hs)
      rw [mem_interior_iff_mem_nhds]
      rcases hz with rfl | rfl
      · exact mem_of_superset (Ioo_mem_nhds (show t < u by linarith) (show u < s by linarith))
          (Ioo_subset_Icc_self.trans (hi.ordConnected.out ht.1 hs'))
      · exact mem_of_superset (Ioo_mem_nhds (show s < u by linarith) (show u < t by linarith))
          (Ioo_subset_Icc_self.trans (hi.ordConnected.out hs' ht.1))
  obtain ⟨u, hu', hlate⟩ := htail
  have hseg := hi.ordConnected.uIcc_subset hs' hu'
  have hk := (isCompact_uIcc.image_of_continuousOn (hc.mono hseg)).union
    (isCompact_closedBall a δ)
  have hsub : θ '' L ⊆ θ '' uIcc s u ∪ Metric.closedBall a δ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge (z * u) (z * t) with hlt | hle
    · exact Or.inr (hlate t ht hlt)
    · left
      refine ⟨t, ?_, rfl⟩
      have ht' : 0 ≤ z * (t - s) := ht.2
      rw [uIcc, mem_Icc]
      rcases hz with rfl | rfl
      · exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_left (by linarith)⟩
      · exact ⟨(min_le_left _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩
  have hcl := closure_minimal hsub hk.isClosed
  exact ⟨hk.of_isClosed_subset isClosed_closure hcl,
    hcl.trans (union_subset (image_subset_iff.mpr (fun _ ht ↦ hu (hseg ht))) hball)⟩

/-- Corollary 1.2 (cor:locally-definable). The restriction interval is convex and has nonempty
interior. -/
theorem local_interval (hi : Convex ℝ I) (hs : s ∈ interior I) (hz : IsSign z) :
    let L := I ∩ {t | 0 ≤ z * (t - s)}
    Convex ℝ L ∧ (interior L).Nonempty := by
  intro L
  constructor
  · unfold L
    simp only [mul_sub, sub_nonneg]
    exact hi.inter (convex_halfSpace_ge (LinearMap.mul ℝ ℝ z).isLinear _)
  · obtain ⟨u, hu, hlt⟩ := oriented_later hs hz
    refine ⟨u, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    have hnear : {t : ℝ | z * s < z * t} ∈ 𝓝 u :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hlt
    exact inter_mem (mem_interior_iff_mem_nhds.mp hu)
      (mem_of_superset hnear (fun t ht ↦ by
        change 0 ≤ z * (t - s)
        rw [mul_sub]
        exact sub_nonneg.mpr (le_of_lt ht)))

/-- Corollary 1.2 (cor:locally-definable), reduced to Lemma 7.2 and Theorem 1.1.
Both dependencies are explicit arguments. -/
theorem local_of_cluster_euclidean (hcluster : OpenClusterStatement)
    (heuclidean : EuclideanIncidenceStatement) : LocalIncidenceStatement := by
  intro S n U ho F hF hf A _ ha I hi s hs z hz a hau θ hc hu hd hl
  obtain ⟨R, hR, hb⟩ := local_balls ho hf ha hau
  have hlim := local_limits hcluster ho hF hR hb hi hs hz hc hu hd hl
  obtain ⟨hk, hku⟩ := local_image_closure ho hau hi hs hz hc.continuousOn hu hlim
  obtain ⟨W, hw, hwk⟩ := local_cover ho hf ha hk hku
  let L := I ∩ {t | 0 ≤ z * (t - s)}
  have hsub : L ⊆ I := inter_subset_left
  have hmap : MapsTo θ L W := fun t ht ↦ hwk (subset_closure ⟨t, ht, rfl⟩)
  obtain ⟨hconv, hne⟩ := local_interval hi hs hz
  have hresult := heuclidean S n W hw.isOpen F (hF.mono hw.subset) hw.energy
    (A ∩ W) inter_subset_right hw.target L hconv hne θ (hc.mono hsub) hmap
    (fun t ht ↦ (hd t (hsub ht)).mono hsub)
  have he : L ∩ θ ⁻¹' (A ∩ W) = (I ∩ θ ⁻¹' A) ∩ {t | 0 ≤ z * (t - s)} := by
    ext t
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h ↦
      ⟨⟨h.1.1, h.2⟩, h.1.2, hmap (show t ∈ L from ⟨h.1.1, h.2⟩)⟩⟩
  rwa [he] at hresult

#print axioms local_image_closure
#print axioms local_interval
#print axioms local_of_cluster_euclidean


/-- Corollary 1.2 (cor:locally-definable), reduced to Theorem 1.3 and Lemma 7.2. -/
theorem local_of_cluster_ambient (hcluster : OpenClusterStatement)
    (hambient : AmbientIncidenceStatement) : LocalIncidenceStatement :=
  local_of_cluster_euclidean hcluster (euclidean_of_ambient hambient)

#print axioms local_of_cluster_ambient

end DefinableGradient
