module

public import DefinableGradient.Exceptional
public import DefinableGradient.DistanceTests

/-!
# Normal coordinates and cleared widths

Settings 2.50 and 3.7. The dimension d is determined by m and k.
The coordinates in each ordered pair are concatenated in the order
of the two factors when testing definability or Euclidean convergence.
-/

@[expose] public section
noncomputable section
open Set WithLp
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Blocks Time

/-- Setting 2.50 (set:normal). Positive ambient dimension d = m+k. -/
def dim (m : ℕ) (k : ℕ+) : ℕ+ := ⟨m + k.val, Nat.add_pos_right m k.property⟩

/-- Setting 2.50 (set:normal). Matrix of the derivative in orthonormal coordinates. -/
def jacobian {a b : ℕ} (f : Point a → Point b) (x : Point a) :
    Matrix (Fin b) (Fin a) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

/-- Setting 2.50 (set:normal). Flatten a rectangular frame in row-major order. -/
def flatten {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℝ) : Point (a * b) :=
  toLp 2 (fun i ↦ N (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- Setting 2.50 (set:normal), including the full data of Setting 2.6.
The frame identity is split into its two column blocks. -/
structure Normal where
  m : ℕ
  k : ℕ+
  S : OMinimal
  L : ℝ
  ε : ℝ
  β : ℚ
  M : Point (dim m k) → Mat (dim m k)
  Ω : Set (Point (dim m k))
  F : Point (dim m k) → ℝ
  X : Point (dim m k) → Point (dim m k)
  J : Set ℝ
  x : ℝ → Point (dim m k)
  flow : LocalFlow S (dim m k) L ε β M Ω F X J x
  𝓓 : Set (Set ℝ)
  time : IsTimeFilter J 𝓓
  U : Set (Point m)
  base : IsOpen U ∧ S.DefSet U
  h : Point m → Point k
  graph : ContDiffOn ℝ 2 h U ∧ S.DefMap U h ∧ ∃ C, LipschitzOnWith C h U
  N : Point m → Matrix (Fin (dim m k)) (Fin k) ℝ
  frame : ContDiffOn ℝ 1 N U ∧ S.DefMap U (flatten ∘ N)
  P : Point m → Point (dim m k)
  position : MapsTo P U (Metric.ball 0 ε) ∧ ∀ y ∈ U, P y = concatenate y (h y)
  g : Point m → Mat m
  metric : ∀ y ∈ U, g y = (jacobian P y).transpose * M (P y) * jacobian P y
  normalFrame : ∀ y ∈ U,
    (N y).transpose * M (P y) * jacobian P y = 0 ∧
    (N y).transpose * M (P y) * N y = 1
  T : Set (Point m × Point k)
  tube : T ⊆ U ×ˢ univ ∧ IsOpen T ∧
    S.DefSet ((fun z : Point m × Point k ↦ concatenate z.1 z.2) '' T) ∧ U ×ˢ {0} ⊆ T
  V : Set (Point (dim m k))
  openV : IsOpen V
  Φ : Point m × Point k → Point (dim m k)
  invΦ : Point (dim m k) → Point m × Point k
  chart : ContDiffOn ℝ 1 Φ T ∧ ContDiffOn ℝ 1 invΦ V ∧
    MapsTo Φ T V ∧ MapsTo invΦ V T ∧ LeftInvOn invΦ Φ T ∧ RightInvOn invΦ Φ V
  expression : ∀ z ∈ T, Φ z = P z.1 + Matrix.toEuclideanLin (N z.1) z.2
  𝓙 : Set ℝ
  visits : 𝓙 ∈ 𝓓 ∧ 𝓙 = J ∩ x ⁻¹' V
  B : ℝ → Point m
  n : ℝ → Point k
  coords : ∀ t ∈ 𝓙, (B t, n t) ∈ T ∧ (B t, n t) = invΦ (x t)
  complete : CompleteOpenType S J 𝓓 𝓙 B
  clearance : Clearance S 𝓓 𝓙 B (fun t ↦ ‖n t‖)
  vanishing : HasLimit 𝓓 𝓙 (fun t ↦ concatenate (B t) (n t)) 0
  r : ℝ → ℝ
  ρ : ℝ → ℝ
  radii : ContinuousOn r 𝓙 ∧ ContinuousOn ρ 𝓙 ∧
    ∀ t ∈ 𝓙, r t = ρ t ∧ ρ t = ‖n t‖
  ω : ℝ → Point k
  direction : ∀ t ∈ 𝓙 \ r ⁻¹' {0}, ω t = (r t)⁻¹ • n t

/-- Setting 3.7 (set:width) and Lemma 3.6 (lem:width-restriction).
The positive distance to the complement and the open collar. -/
def Collar (C : Normal) (δ : Point C.m → ℝ) (η : ℝ) : Prop :=
  (∀ y ∈ C.U, 0 < δ y ∧ δ y = Metric.infDist y C.Uᶜ) ∧
  η ∈ Ioo (0 : ℝ) 1 ∧
  ∀ y ∈ C.U, ∀ v : Point C.k, ‖v‖ < η * δ y → (y, v) ∈ C.T

/-- Lemma 3.6 (lem:width-restriction). Both conclusions on the normal chart. -/
def WidthRestrictionStatement : Prop :=
  ∀ C : Normal, 1 ≤ C.m → 0 ∉ C.U →
    ∀ (δ : Point C.m → ℝ) (H η : ℝ), 1 ≤ H → Collar C δ η →
    (∀ y ∈ C.U, δ y * ‖fderiv ℝ C.N y‖ ≤ H) →
    ∀ a : Point C.m → ℝ, (∀ y ∈ C.U, 0 < a y) → C.S.DefScalar C.U a →
      HasLimit C.𝓓 C.𝓙 (C.P ∘ C.B) 0 ∧
      ∃ W ⊆ C.U, IsOpen W ∧ C.S.DefSet W ∧ C.𝓙 ∩ C.B ⁻¹' W ∈ C.𝓓 ∧
        ContDiffOn ℝ 3 a W ∧ ∀ y ∈ W, ∀ v : Point C.k,
          ‖v‖ < η * Metric.infDist y Wᶜ → (y, v) ∈ C.T ∩ (W ×ˢ univ)

/-- Setting 3.7 (set:width). Smoothness, collar and width assumptions. -/
structure Width extends Normal where
  positiveDim : 1 ≤ m
  avoidsOrigin : 0 ∉ U
  origin : HasLimit 𝓓 𝓙 (P ∘ B) 0
  smoothH : ContDiffOn ℝ 3 h U
  smoothN : ContDiffOn ℝ 2 N U
  smoothM : ContDiffOn ℝ 2 (M ∘ P) U
  δ : Point m → ℝ
  η : ℝ
  collar : Collar toNormal δ η
  a : Point m → ℝ
  width : ContDiffOn ℝ 3 a U ∧ (∀ y ∈ U, 0 < a y) ∧ S.DefScalar U a
  small : HasLimit 𝓓 𝓙 (a ∘ B) 0
  cleared : Clearance S 𝓓 𝓙 B (a ∘ B)

/-- Setting 3.7 (set:width), the induced family on the base. -/
def Width.family (C : Width) : Set (Set (Point C.m)) :=
  {E | E ⊆ C.U ∧ C.S.DefSet E ∧ C.𝓙 ∩ C.B ⁻¹' E ∈ C.𝓓}

#print axioms dim
#print axioms jacobian
#print axioms flatten
#print axioms Normal
#print axioms Collar
#print axioms WidthRestrictionStatement
#print axioms Width
#print axioms Width.family

/-- Lemma 3.35 (nri:r3:good), the vertical matrix in equation s3-vertical-limit. -/
def vertical (C : Width) (y : Point C.m) : Mat C.k :=
  let top : Matrix (Fin C.m) (Fin C.k) ℝ :=
    fun i j ↦ (C.N y) (i.castAdd C.k.val) j
  let bottom : Mat C.k := fun i j ↦ (C.N y) (i.natAdd C.m) j
  bottom - jacobian C.h y * top

/-- Lemma 3.35 (nri:r3:good), all three conclusions. The index j has j+1=k
so the positive rank bound is imposed precisely at k−1. -/
def FiniteExceptionalStatement : Prop :=
  ∀ (C : Width), 2 ≤ C.k.val →
  ∀ (j : ℕ+) (hj : j ≤ dim C.m C.k), j.val + 1 = C.k.val →
    RankBound C.S (dim C.m C.k) j C.J C.x hj C.time.nonempty C.time.isOpen C.time.ordConnected →
    ∀ K : ℝ, 1 ≤ K →
    ∀ 𝓐 ∈ Blocks.Part (univ : Set (Point (dim C.m C.k))), 𝓐.Finite →
    (∀ A ∈ 𝓐, C.S.DefSet A) →
    ∀ (b : ℝ → Point C.m) (ζ : ℝ → Point C.k), (∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t) →
    let u := fun t ↦ (C.a (C.B t))⁻¹ • C.n t
    let S := Metric.closedBall (0 : Point C.k) K
    let L := C.𝓙 ∩ u ⁻¹' S
    ∀ v : ℝ → Point C.k, (∀ t ∈ C.J ∩ b ⁻¹' C.U, C.a (b t) • v t = ζ t - C.h (b t)) →
    ∃ A : Mat C.k, ∃ Γ ⊆ S, Γ.Finite ∧
      (A.det ≠ 0 ∧ HasLimit C.𝓓 C.𝓙 (fun t ↦ ‖vertical C (C.B t) - A‖) 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ L ⊆ C.J ∩ b ⁻¹' C.U ∧
        ∀ t ∈ D ∩ L, ‖v t - Matrix.toEuclideanLin A (u t)‖ < ε) ∧
      (∀ w ∈ S \ Γ, ∃ D ∈ C.𝓓, ∃ l : ℕ+, ∃ ε : ℝ, 0 < ε ∧
        ∀ I, IsBlock C.J I → I ⊆ D ∩ L →
          sSup ((fun t ↦ ‖u t - w‖) '' I) < ε → I ∈ PieceBlocks C.J C.x 𝓐 l)

#print axioms vertical
#print axioms FiniteExceptionalStatement

/-- Lemma 3.6(ii) (lem:width-restriction), equation width-collar after
restriction to any smaller base W. -/
theorem collar_restriction (C : Normal) (h0 : 0 ∉ C.U) {δ : Point C.m → ℝ} {η : ℝ}
    (hc : Collar C δ η) {W : Set (Point C.m)} (hW : W ⊆ C.U) :
    ∀ y ∈ W, ∀ v : Point C.k, ‖v‖ < η * Metric.infDist y Wᶜ → (y, v) ∈ C.T ∩ (W ×ˢ univ) := by
  intro y hy v hv
  have hle : Metric.infDist y Wᶜ ≤ δ y := by
    rw [(hc.1 y (hW hy)).2]
    exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hW) ⟨0, h0⟩
  exact ⟨hc.2.2 y (hW hy) v (hv.trans_le (mul_le_mul_of_nonneg_left hle hc.2.1.1.le)),
    hy, mem_univ _⟩

/-- Lemma 3.6(i) (lem:width-restriction), the subtraction step after
the vanishing estimate for the normal correction. -/
theorem origin_of_normal_vanishing (C : Normal)
    (h : HasLimit C.𝓓 C.𝓙 (fun t ↦ Matrix.toEuclideanLin (C.N (C.B t)) (C.n t)) 0) :
    HasLimit C.𝓓 C.𝓙 (C.P ∘ C.B) 0 := by
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := C.flow.endpoint (ε / 2) (half_pos hε)
  refine C.time.upward (C.time.inter (C.time.tail s hs) (h (ε / 2) (half_pos hε))) ?_
    (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  rintro t ⟨⟨ht, hts⟩, ht', hsmall⟩
  have hv : C.x t ∈ C.V := (show t ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht').2
  have hi := C.chart.2.2.2.2.2 hv
  obtain ⟨hp, he⟩ := C.coords t ht'
  rw [← he, C.expression _ hp] at hi
  refine ⟨ht', ?_⟩
  simp only [Function.comp_apply, sub_zero] at hsmall ⊢
  rw [eq_sub_of_add_eq hi]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hs' t ht hts) hsmall).trans_eq (add_halves ε))

#print axioms collar_restriction
#print axioms origin_of_normal_vanishing

/-- Lemma 3.8(i) (lem:clearance). Complete open type on the selected
intervals induces a complete open family of sets on the base. -/
theorem Width.complete_family (C : Width) :
    CompleteOpenFamily (m := ⟨C.m, C.positiveDim⟩) C.S C.U C.family := by
  have hB (t : ℝ) (ht : t ∈ C.𝓙) : C.B t ∈ C.U :=
    (C.tube.1 (C.coords t ht).1).1
  refine ⟨C.base.1, C.base.2, fun _ h ↦ ⟨h.1, h.2.1⟩, ?_, ?_, ?_⟩
  · intro V hV
    change dimension V = (C.m : EReal)
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨k, i, rfl, _⟩
      have hk : k ≤ C.m := by
        have h := Fintype.card_le_of_embedding i
        rw [Fintype.card_fin, Fintype.card_fin] at h
        exact h
      rw [← EReal.coe_natCast, ← EReal.coe_natCast]
      exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hk)
    · by_contra! hd
      have hmem := C.time.inter hV.2.2 ((C.complete V hV.2.1).2 hd)
      apply C.time.proper
      have hem : (C.𝓙 ∩ C.B ⁻¹' V) ∩ (C.J \ (C.𝓙 ∩ C.B ⁻¹' V)) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ ht ↦ ht.2.2 ht.1)
      exact hem ▸ hmem
  · intro E hE F hF D hD hdef hsub
    refine ⟨hD, hdef, C.time.upward (C.time.inter hE.2.2 hF.2.2) ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
    exact fun _ ht ↦ ⟨ht.1.1, hsub ⟨ht.1.2, ht.2.2⟩⟩
  · intro E hE hd
    rcases (C.complete E hd).1 with h | h
    · exact Or.inl ⟨hE, hd, h⟩
    · refine Or.inr ⟨sdiff_subset, C.S.difference C.base.2 hd,
        C.time.upward (C.time.inter C.visits.1 h) ?_
          (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
      exact fun t ht ↦ ⟨ht.1, hB t ht.1, fun he ↦ ht.2.2 ⟨ht.1, he⟩⟩

#print axioms Width.complete_family

/-- Lemma 3.8(ii) (lem:clearance), persistence on closed balls at each scale. -/
def Width.Persistence (C : Width) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ E ∈ C.family, ∃ D ∈ C.family,
    ∀ y ∈ D, Metric.closedBall y (R * C.a y) ⊆ E

/-- Definition 3.4(i) in the base case of Lemma 3.8(iii) (lem:clearance). -/
def Width.Osmall (C : Width) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Point C.m → Y) (g : Point C.m → ℝ) : Prop :=
  FamilyLittleO (m := ⟨C.m, C.positiveDim⟩) (n := 0) C.family C.U f g

/-- Lemma 3.8 (lem:clearance), all four conclusions. -/
def PersistenceStatement : Prop :=
  ∀ C : Width, CompleteOpenFamily (m := ⟨C.m, C.positiveDim⟩) C.S C.U C.family ∧
    C.Persistence ∧
    (C.Osmall C.a C.δ ∧ C.Osmall C.a (fun y ↦ ‖y‖) ∧
      C.Osmall (fderiv ℝ C.a) (fun _ ↦ 1)) ∧
    (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ q : ℕ+, ∀ E ∈ C.family, IsOpen E →
      ∀ f : Point C.m → Point q, Bornology.IsBounded (f '' E) → C.S.DefMap E f →
        ContDiffOn ℝ 1 f E → ∃ D ∈ C.family, ∀ y ∈ D,
          ∀ z ∈ Metric.closedBall y (R * C.a y), z ∈ E ∧
            |(C.a y)⁻¹ * C.a z - 1| + ‖fderiv ℝ C.a z‖ + C.a y * ‖fderiv ℝ f z‖ ≤ ε)

/-- Lemma 3.8(iii) (lem:clearance), the first two ratios follow from (ii)
by testing the whole base at the reciprocal tolerance. -/
theorem Width.ratios_of_persistence (C : Width) (hp : C.Persistence) :
    C.Osmall C.a C.δ ∧ C.Osmall C.a (fun y ↦ ‖y‖) := by
  have hU : C.U ∈ C.family := by
    refine ⟨Subset.rfl, C.base.2, C.time.upward C.visits.1 ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
    exact fun t ht ↦ ⟨ht, (C.tube.1 (C.coords t ht).1).1⟩
  have hratio (g : Point C.m → ℝ) (hg : ∀ y ∈ C.U, C.δ y ≤ g y) : C.Osmall C.a g := by
    intro ε hε
    obtain ⟨D, hD, hball⟩ := hp ε⁻¹ (inv_pos.mpr hε) C.U hU
    refine ⟨D, hD, ?_⟩
    intro y hy hdy
    have hdy' : y ∈ D := hdy
    have hle : ε⁻¹ * C.a y ≤ C.δ y := by
      rw [(C.collar.1 y hy).2]
      by_contra! h
      obtain ⟨z, hz, hlt⟩ := (Metric.infDist_lt_iff ⟨0, C.avoidsOrigin⟩).mp h
      exact hz (hball y hdy' (Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hlt.le)))
    rw [Real.norm_of_nonneg (C.width.2.1 y hy).le]
    exact (inv_mul_le_iff₀ hε).mp (hle.trans (hg _ hy))
  refine ⟨hratio _ (fun _ _ ↦ le_rfl), hratio _ ?_⟩
  intro y hy
  rw [(C.collar.1 y hy).2, ← dist_zero_right y]
  exact Metric.infDist_le_dist_of_mem C.avoidsOrigin

#print axioms Width.Persistence
#print axioms Width.Osmall
#print axioms PersistenceStatement
#print axioms Width.ratios_of_persistence

end DefinableGradient.NormalChart
