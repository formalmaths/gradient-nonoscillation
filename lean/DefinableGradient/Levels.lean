module

public import DefinableGradient.GraphChart
public import DefinableGradient.Cap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Full level selection and comparison on bounded profiles -/

@[expose] public section
noncomputable section
open Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology
namespace DefinableGradient.Levels
open NormalChart

/-- Setting 3.20 (set:level-data), disk and spherical profiles. -/
structure Level where
  S : OMinimal
  m : ℕ+
  k : ℕ+
  Λ : ℝ
  bound : 1 ≤ Λ
  U : Set (Point m)
  base : IsOpen U ∧ S.DefSet U
  K : Set (Point k)
  compact : K.Nonempty ∧ IsCompact K ∧ S.DefSet K
  proj : Point k → Mat k
  projection : (∀ u ∈ K, proj u = 1) ∨
    (∀ u ∈ K, ‖u‖ = 1 ∧ proj u = 1 - vecMulVec u.ofLp u.ofLp)
  D : Set (Point m × Point k)
  domain : D ⊆ U ×ˢ univ ∧ IsOpen D ∧ S.DefSet (joint '' D)
  DK : Set (Point m × Point k)
  restricted : DK = D ∩ (U ×ˢ K)
  fiber : Point m → Set (Point k)
  fibers : ∀ y ∈ U, fiber y = {u ∈ K | (y, u) ∈ DK}
  H : Point m × Point k → ℝ
  energy : ContDiffOn ℝ 1 H D ∧ Bornology.IsBounded (H '' D) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (singletonCoord (H z))) '' D)
  a : Point m → ℝ
  width : ContDiffOn ℝ 2 a U ∧ (∀ y ∈ U, 0 < a y) ∧ S.DefScalar U a
  G : Point m → Mat m
  metric : ContDiffOn ℝ 2 G U ∧ S.DefMatrix U G ∧ MetricValues U G ∧
    ∀ y ∈ U, max ‖G y‖ ‖(G y)⁻¹‖ ≤ Λ
  q : Point m × Point k → Point m
  A : Point m × Point k → Point k
  derivatives : ∀ z ∈ DK, q z = gradient (fun y ↦ H (y, z.2)) z.1 ∧
    A z = (a z.1)⁻¹ • toEuclideanLin (proj z.2) (gradient (fun u ↦ H (z.1, u)) z.2)
  E : Set (Point m × ℝ)
  levels : E = {z | z.1 ∈ U ∧ ∃ u ∈ fiber z.1, H (z.1, u) = z.2}
  data : Point m × Point k → Point k × Point m × Point k
  triple : ∀ z ∈ DK, data z = (z.2, q z, A z)
  fixed : Point m × ℝ → Set (Point k × Point m × Point k)
  fixedLevel : ∀ z ∈ E, fixed z = closure {p | p.1 ∈ K ∧
    ∃ u ∈ fiber z.1, H (z.1, u) = z.2 ∧ p = data (z.1, u)}
  F : Point m → Point k × Point m × Point k → ℝ
  cost : ∀ y ∈ U, ∀ p, p.1 ∈ K →
    F y p = ⟪p.2.1, toEuclideanLin (G y)⁻¹ p.2.1⟫ + ‖p.2.2‖^2

/-- Lemma 3.21 (lem:level-choice), coordinates in lexicographic order. -/
def triple {m k : ℕ} (z : Point k × Point m × Point k) :=
  concatenate z.1 (joint z.2)

/-- Lemma 3.21 (lem:level-choice), definable minimizer predicate. -/
def Minimizes (C : Level) (f : Point C.m × ℝ → Point C.k × Point C.m × Point C.k) : Prop :=
  Cap.DefGraph C.S C.E (triple ∘ f) ∧ (∀ z ∈ C.E, (f z).1 ∈ C.K) ∧
  ∀ z ∈ C.E, ∀ p ∈ C.fixed z, f z ∈ C.fixed z ∧
    ProfileLex (concatenate (singletonCoord (C.F z.1 (f z))) (triple (f z)))
      (concatenate (singletonCoord (C.F z.1 p)) (triple p))

/-- Lemma 3.21 (lem:level-choice). Uniqueness on the actual domain. -/
def LevelChoiceStatement : Prop :=
  ∀ C : Level, ∃ f, Minimizes C f ∧ ∀ g, Minimizes C g → EqOn g f C.E

/-- Setting 3.22 (set:profile), selected derivatives on full levels. -/
structure Profile extends Level where
  σ : Point m × ℝ → Point k
  qstar : Point m × ℝ → Point m
  Astar : Point m × ℝ → Point k
  f : Point m × ℝ → Point k × Point m × Point k
  definitions : Cap.DefGraph S E σ ∧ Cap.DefGraph S E qstar ∧ Cap.DefGraph S E Astar ∧
    MapsTo σ E K ∧ Minimizes toLevel f
  selected : ∀ z ∈ E, f z = (σ z, qstar z, Astar z)

/-- Lemma 3.23 (lem:level-chain), both sides applied to arbitrary directions. -/
def LevelChainStatement : Prop :=
  ∀ (C : Profile) (p : ℕ+) (O : Set (Point p)), IsOpen O → C.S.DefSet O →
  ∀ (Y : Point p → Point C.m) (f : Point p → ℝ),
  ContDiffOn ℝ 1 Y O → MapsTo Y O C.U → C.S.DefMap O Y →
  ContDiffOn ℝ 1 f O → C.S.DefScalar O f →
  ∀ b : Point p → Point C.m × ℝ, MapsTo b O C.E → (∀ z ∈ O, b z = (Y z, f z)) →
  let θ := C.σ ∘ b
  ContDiffOn ℝ 1 (C.f ∘ b) O → ∀ z ∈ O, ∀ d,
    fderiv ℝ f z d = ⟪C.qstar (b z), fderiv ℝ Y z d⟫ +
      C.a (Y z) * ⟪C.Astar (b z), fderiv ℝ θ z d⟫

/-- Setting 3.26 (set:comparison), both differential inequalities. -/
structure Comparison extends Profile where
  T : Set (Set (Point m))
  family : CompleteOpenFamily S U T
  slow : ∀ V ∈ T, IsOpen V → ∀ g : Point m → ℝ, Bornology.IsBounded (g '' V) →
    S.DefScalar V g → ContDiffOn ℝ 1 g V →
    FamilyLittleO (n := 0) T V (fun y ↦ a y • fderiv ℝ g y) (fun _ ↦ 1)
  pDim : ℕ+
  L : ℝ
  constant : 1 ≤ L
  ψ : Point m → Point pDim
  packet : ContDiffOn ℝ 2 ψ U ∧ Bornology.IsBounded (ψ '' U) ∧ S.DefMap U ψ
  Y : Point m × Point k → Point m
  Z : Point m × Point k → Point k
  tangent : ∀ z ∈ DK, toEuclideanLin (proj z.2) (Z z) = Z z
  visits : Set (Point m) → Set (Point m × Point k)
  restriction : ∀ V ⊆ U, visits V = DK ∩ (V ×ˢ K)
  p : Point m × Point k → ℝ
  speed : ∀ z ∈ DK, p z = ‖fderiv ℝ ψ z.1 (Y z)‖
  inequalities : ∀ ε : ℝ, 0 < ε → ∃ V ∈ T, ∀ z ∈ visits V,
    max ‖Y z + toEuclideanLin (G z.1)⁻¹ (q z)‖ ‖a z.1 • Z z + A z‖ ≤
      ε * ‖A z‖ + L * a z.1 * p z

/-- Setting 3.27 (set:reserve), square and denominator of the work integral. -/
structure Reserve extends Comparison where
  V : Set (Point m)
  mem : V ∈ T ∧ IsOpen V
  n : ℕ+
  j : Point m → Point n
  rows : ContDiffOn ℝ 2 j V ∧ Bornology.IsBounded (j '' V) ∧ S.DefMap V j ∧
    ∀ y ∈ V, ∀ b, ‖fderiv ℝ ψ y b‖ ≤ ‖fderiv ℝ j y b‖
  levelsV : Set (Point m × ℝ)
  restrictedLevels : levelsV = E ∩ (V ×ˢ univ)
  X : Point m × ℝ → Point m
  P : Point m × ℝ → ℝ
  μ : Point m × ℝ → ℝ
  reserve : ∀ z ∈ levelsV, X z = -toEuclideanLin (G z.1)⁻¹ (qstar z) ∧
    P z = ‖fderiv ℝ j z.1 (X z)‖ ∧ μ z = √(‖Astar z‖^2 + (a z.1 * P z)^2)
  sq : Point m × Point k → ℝ
  Q : Point m × Point k → ℝ
  b : Point m × Point k → Point m
  square : ∀ z ∈ visits V, ∀ E : ℝ, E = H z →
    0 ≤ sq z ∧ b z = q z - qstar (z.1, E) ∧
    sq z ^ 2 = ⟪b z, toEuclideanLin (G z.1)⁻¹ (b z)⟫ + ‖A z‖^2 + ‖Astar (z.1, E)‖^2 ∧
    Q z = -⟪b z, Y z⟫ - a z.1 * ⟪A z, Z z⟫

/-- Lemma 3.28 (lem:work-square), all four pointwise inequalities. -/
def WorkSquareStatement : Prop :=
  ∀ C : Reserve, ∀ B : ℝ, B = 4 * C.L * (1 + C.Λ) →
  ∃ R : ℝ, 1 ≤ R ∧ ∃ W ∈ C.T, W ⊆ C.V ∧
    ∀ z ∈ C.visits W, ∀ E : ℝ, E = C.H z →
    C.Q z ≥ 7 * C.sq z ^ 2 / 16 - B * C.a z.1 * C.p z * C.sq z ∧
    C.a z.1 * ‖C.Z z‖ ≤ 2 * C.sq z + C.L * C.a z.1 * C.p z ∧
    C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖ ≤ 2 * C.a z.1 * C.P (z.1, E) + C.sq z ∧
    C.Q z ≥ C.μ (z.1, E) * (C.sq z / 8 - R * C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖)

/-- Lemma 3.29 (lem:work-primitive), the primitive in the moving label. -/
def primitive {m : ℕ} (f : Point m × ℝ → ℝ) (y : Point m) (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t, f (y, v)

/-- Lemma 3.29 (lem:work-primitive), uniform convergence on the closed interval. -/
def Uniform {m : ℕ+} (T : Set (Set (Point m))) (V : Set (Point m))
    (D : Point m → ℝ → ℝ) (d : ℝ → ℝ) : Prop :=
  FamilyLittleO (m := m) (n := 0) T V
    (fun y ↦ sSup ((fun t ↦ |D y t - d t|) '' Icc 0 1)) (fun _ ↦ 1)

/-- Lemma 3.29 (lem:work-primitive), the density conditions used also in 3.30 and 3.32. -/
def Density {m : ℕ} (S : OMinimal) (V : Set (Point m)) (M : ℝ) (f : Point m × ℝ → ℝ) :=
  ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1) ∧ MapsTo f (V ×ˢ Ioo 0 1) (Ioc 0 M) ∧
    Cap.DefGraph S (V ×ˢ Ioo 0 1) (singletonCoord ∘ f)

/-- Lemma 3.29 (lem:work-primitive), all five conclusions. -/
def WorkPrimitiveStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ+) (M : ℝ), 1 ≤ M →
  ∀ (U : Set (Point m)) T, CompleteOpenFamily S U T →
  ∀ V ∈ T, IsOpen V → ∀ f, Density S V M f →
  ∀ D : Point m × ℝ → ℝ, (∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t) →
  ∃ W ∈ T, IsOpen W ∧ W ⊆ V ∧ ∃ (p : ℕ+) (L : ℝ), 1 ≤ L ∧
  ∃ j : Point m → Point p, ContDiffOn ℝ 2 j W ∧ Bornology.IsBounded (j '' W) ∧ S.DefMap W j ∧
  ∃ d : ℝ → ℝ, MonotoneOn d (Icc 0 1) ∧ ContinuousOn d (Icc 0 1) ∧ MapsTo d (Icc 0 1) (Icc 0 M) ∧
    ContinuousOn D (V ×ˢ Icc 0 1) ∧
    (∀ y ∈ V, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
      D (y, t) - D (y, s) ∈ Icc 0 (M * (t - s))) ∧
    Uniform T V (Function.curry D) d ∧
    (∀ y ∈ W, ∀ b, IntervalIntegrable (fun v ↦ |fderiv ℝ (fun x ↦ f (x, v)) y b|) volume 0 1 ∧
      (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun x ↦ f (x, v)) y b|) ≤
      L * ‖fderiv ℝ j y b‖) ∧
    ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d s < d t →
      ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ θ : ℝ, 0 < θ ∧ ∃ E ∈ T, l < h ∧ E ⊆ W ∧
        ∀ y ∈ E, ∀ v ∈ Icc l h, θ ≤ f (y, v)

/-- Lemma 3.25 and Theorem 3.30 (eq:band-chain, eq:strict-chain). -/
def Chain (C : Profile) (e : Point C.m × ℝ → ℝ) (σ : Point C.m × ℝ → Point C.k)
    (y : Point C.m) (v E : ℝ) : Prop :=
  0 < deriv (fun t ↦ e (y, t)) v ∧
  deriv (fun t ↦ e (y, t)) v = C.a y * ⟪C.Astar (y, E), deriv (fun t ↦ σ (y, t)) v⟫ ∧
  gradient (fun x ↦ e (x, v)) y = C.qstar (y, E) +
    C.a y • toEuclideanLin (jacobian (fun x ↦ σ (x, v)) y)ᵀ (C.Astar (y, E))

/-- Theorems 3.30 and 3.32 (eq:strict-contact, eq:work-barrier). -/
def contact (C : Comparison) (e : Point C.m × ℝ → ℝ) (z : Point C.m × Point C.k)
    (v : ℝ) : ℝ :=
  fderiv ℝ C.H z (C.Y z, C.Z z) - fderiv ℝ (fun y ↦ e (y, v)) z.1 (C.Y z)

/-- Theorem 3.30 (nri:tilted:strict), strict barriers at equal energies. -/
def StrictStatement : Prop :=
  ∀ (C : Reserve) (M : ℝ), 1 ≤ M →
  let D := C.V ×ˢ Ioo (0 : ℝ) 1
  ∀ (e : Point C.m × ℝ → ℝ) (σ : Point C.m × ℝ → Point C.k),
  ContDiffOn ℝ 2 e D → ContDiffOn ℝ 2 σ D →
  Cap.DefGraph C.S D (singletonCoord ∘ e) → Cap.DefGraph C.S D σ →
  (∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, ∀ E, E = e (y, v) →
    (y, E) ∈ C.levelsV ∧ ‖deriv (fun t ↦ σ (y, t)) v‖ ≤ M ∧ Chain C.toProfile e σ y v E) →
  (∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ C.V ∧ ∀ y ∈ W, ∀ v ∈ Ioo 0 1, ∀ c,
    ‖fderiv ℝ C.ψ y c‖ + ‖fderiv ℝ (fun x ↦ σ (x, v)) y c‖ ≤ ε * ‖fderiv ℝ C.j y c‖) →
  ∀ f, Density C.S C.V M f →
  (∀ y ∈ C.V, ∀ v ∈ Ioo 0 1,
    deriv (fun t ↦ e (y, t)) v = C.a y * C.μ (y, e (y, v)) * f (y, v)) →
  ∀ d : ℝ → ℝ, ContinuousOn d (Icc 0 1) → Uniform C.T C.V (primitive f) d →
  ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d s < d t →
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ W ∈ C.T, l < h ∧ W ⊆ C.V ∧
      ∀ z ∈ C.visits W, ∀ v ∈ Icc l h, C.H z = e (z.1, v) →
        contact C.toComparison e z v ≤ -(C.sq z)^2 / 4 ∧ -(C.sq z)^2 / 4 < 0

/-- Lemmas 3.24 and 3.25 (eq:parameter-pieces, eq:band-range). -/
def Pieces {r s : ℕ} (A : Set ℝ) (α β : Fin r → ℝ) (g : Fin s → ℝ) : Prop :=
  (∀ i, α i < β i) ∧ (∀ i j, i < j → β i ≤ α j) ∧ StrictMono g ∧
  (∀ j, g j ∉ ⋃ i, Ioo (α i) (β i)) ∧ A = (⋃ i, Ioo (α i) (β i)) ∪ range g

/-- Lemma 3.25 (lem:bands), bands and exceptional graphs over one base. -/
def Bands (C : Profile) (V : Set (Point C.m)) : Prop :=
  IsOpen V ∧ C.S.DefSet V ∧ ∃ (r s : ℕ) (α β : Fin r → Point C.m → ℝ)
    (g : Fin s → Point C.m → ℝ) (e : Fin r → Point C.m × ℝ → ℝ)
    (σ : Fin r → Point C.m × ℝ → Point C.k) (τ : Fin s → Point C.m → Point C.k),
  let D := V ×ˢ Ioo (0 : ℝ) 1
  (∀ i, ContDiffOn ℝ 2 (α i) V ∧ ContDiffOn ℝ 2 (β i) V ∧
    C.S.DefScalar V (α i) ∧ C.S.DefScalar V (β i) ∧
    ContDiffOn ℝ 2 (e i) D ∧ ContDiffOn ℝ 2 (σ i) D ∧ MapsTo (σ i) D C.K ∧
    Cap.DefGraph C.S D (singletonCoord ∘ e i) ∧ Cap.DefGraph C.S D (σ i)) ∧
  (∀ j, ContDiffOn ℝ 2 (g j) V ∧ ContDiffOn ℝ 2 (τ j) V ∧ MapsTo (τ j) V C.K ∧
    C.S.DefScalar V (g j) ∧ C.S.DefMap V (τ j)) ∧
  (∀ y ∈ V, Pieces {E | (y, E) ∈ C.E} (fun i ↦ α i y) (fun i ↦ β i y) (fun j ↦ g j y)) ∧
  (∀ y ∈ V, ∀ i, StrictMonoOn (fun t ↦ e i (y, t)) (Ioo 0 1) ∧
    BijOn (fun t ↦ e i (y, t)) (Ioo 0 1) (Ioo (α i y) (β i y))) ∧
  (∀ i, ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e i z)) D ∧
    ∀ y ∈ V, ∀ v ∈ Ioo 0 1, σ i (y, v) = C.σ (y, e i (y, v)) ∧
      ‖deriv (fun t ↦ σ i (y, t)) v‖ ≤ C.k.val * Metric.diam C.K ∧
      ∀ E, E = e i (y, v) → Chain C (e i) (σ i) y v E) ∧
  ∀ j, ContDiffOn ℝ 2 (fun y ↦ C.f (y, g j y)) V ∧
    ∀ y ∈ V, ∀ E, E = g j y → τ j y = C.σ (y, E) ∧
      gradient (g j) y = C.qstar (y, E) +
        C.a y • toEuclideanLin (jacobian (τ j) y)ᵀ (C.Astar (y, E))

/-- Lemma 3.25 (lem:bands), the finite disjoint family. -/
def BandsStatement : Prop :=
  ∀ C : Profile, ∃ F : Set (Set (Point C.m)), F.Finite ∧
    dimension (C.U \ ⋃₀ F) < (C.m.val : EReal) ∧ F.Pairwise Disjoint ∧
    ∀ V ∈ F, V ⊆ C.U ∧ Bands C V

/-- Theorem 3.32 (nri:tilted:order), all fifteen conclusions on full levels. -/
def WorkOrderStatement : Prop :=
  ∀ (C : Comparison) (M : ℝ), M = 1 + C.k.val * Metric.diam C.K →
  ∃ V ∈ C.T, IsOpen V ∧ ∃ (n q : ℕ+) (r s : ℕ) (R : ℝ), 1 ≤ R ∧
  ∃ (j : Point C.m → Point n) (l : Point C.m → Point q) (w : Point C.m × ℝ → ℝ)
    (e v f : Fin r → Point C.m × ℝ → ℝ) (d : Fin r → ℝ → ℝ),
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
  (∀ y ∈ V, ({E | (y, E) ∈ C.E} \ ⋃ i, (fun t ↦ e i (y, t)) '' Ioo 0 1).encard ≤ s) ∧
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
        contact C (e i) z t ≤ -‖C.Astar (z.1, e i (z.1, t))‖^2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, t))‖^2 / 4 < 0) ∧
  (∀ a b : ℝ, a < b → ∀ γ, ProfileTrajectory C.DK C.Y C.Z V a b γ →
    w ((γ b).1, C.H (γ b)) - w ((γ a).1, C.H (γ a)) ≤
      -(1 / 16) * (∫ t in a..b, ‖deriv (Prod.snd ∘ γ) t‖) +
        R * (∫ t in a..b, ‖deriv (l ∘ Prod.fst ∘ γ) t‖)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ V ∧
    ∀ a b : ℝ, a < b → ∀ γ, ProfileTrajectory C.DK C.Y C.Z W a b γ →
      w ((γ b).1, C.H (γ b)) - w ((γ a).1, C.H (γ a)) ≤ ε

/-- Lemma 3.24 (lem:band-cells), the graph variables for (t, y, E). -/
def external {p m : ℕ} (z : Point p × Point m × ℝ) := concatenate z.1 (Cap.pair z.2)

/-- Lemma 3.24 (lem:band-cells), the parameterized band decomposition.
A tuple of r vectors is flattened as an r by k matrix for definability. -/
def BandCellsStatement : Prop :=
  ∀ (S : OMinimal) (p m k n : ℕ+) (hkn : k.val ≤ n.val)
    (T : Set (Point p)) (U : Set (Point m)), S.DefSet T → IsOpen U → S.DefSet U →
  ∀ L ⊆ T ×ˢ U ×ˢ (univ : Set ℝ), S.DefSet (external '' L) →
  ∀ (f : Point p × Point m × ℝ → Point n) (b : Point p × Point m × ℝ → Point k),
  S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L) →
  (∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i)) → Bornology.IsBounded (b '' L) →
  let fiber := fun t y ↦ {E | (t, y, E) ∈ L}
  (∀ t ∈ T, ∀ y ∈ U, Bornology.IsBounded (fiber t y)) →
  let slice := fun (V : Set (Point p × Point m)) t ↦ {y ∈ U | (t, y) ∈ V}
  ∃ F : Set (Set (Point p × Point m)), F.Finite ∧ F.Pairwise Disjoint ∧
    (∀ t ∈ T, dimension (U \ ⋃ V ∈ F, slice V t) < (m.val : EReal)) ∧
    ∀ V ∈ F, V ⊆ T ×ˢ U ∧ S.DefSet (joint '' V) ∧
    ∃ (r s : ℕ) (ε : Fin r → Point k) (α β : Point p × Point m → Point r)
      (g : Point p × Point m → Point s) (l h : Point p × Point m → Fin r → Point k),
    (∀ i j, IsSign (ε i j)) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (α z)) '' V) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (β z)) '' V) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (g z)) '' V) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (flatten (fun i ↦ (l z i).ofLp))) '' V) ∧
    S.DefSet ((fun z ↦ concatenate (joint z) (flatten (fun i ↦ (h z i).ofLp))) '' V) ∧
    ∀ t ∈ T, let W := slice V t
    IsOpen W ∧ ContDiffOn ℝ 2 (fun y ↦ α (t, y)) W ∧ ContDiffOn ℝ 2 (fun y ↦ β (t, y)) W ∧
    ContDiffOn ℝ 2 (fun y ↦ g (t, y)) W ∧ ContDiffOn ℝ 2 (fun y ↦ l (t, y)) W ∧
    ContDiffOn ℝ 2 (fun y ↦ h (t, y)) W ∧
    (∀ y ∈ W, Pieces (fiber t y) (α (t, y)).ofLp (β (t, y)).ofLp (g (t, y)).ofLp) ∧
    (∀ j, ContDiffOn ℝ 2 (fun y ↦ f (t, y, g (t, y) j)) W) ∧
    ∀ i : Fin r, (∃ B ⊆ W ×ˢ (univ : Set ℝ), IsOpen B ∧ S.DefSet (Cap.pair '' B) ∧
      B = {z | z.1 ∈ W ∧ z.2 ∈ Ioo (α (t, z.1) i) (β (t, z.1) i)} ∧
      ContDiffOn ℝ 2 (fun z ↦ f (t, z)) B) ∧
    ∀ y ∈ W, let a := α (t, y) i
    let c := β (t, y) i
    let B := fun x ↦ b (t, y, x)
    (∀ E ∈ Ioo a c, ⟪ε i, deriv B E⟫ = ∑ j, |deriv (fun x ↦ B x j) E|) ∧
    Filter.Tendsto (fun x ↦ ‖B x - l (t, y) i‖) (𝓝[>] a) (𝓝 0) ∧
    Filter.Tendsto (fun x ↦ ‖B x - h (t, y) i‖) (𝓝[<] c) (𝓝 0)

#print axioms Level
#print axioms triple
#print axioms Minimizes
#print axioms LevelChoiceStatement
#print axioms Profile
#print axioms LevelChainStatement
#print axioms external
#print axioms BandCellsStatement
#print axioms Pieces
#print axioms Chain
#print axioms Bands
#print axioms BandsStatement
#print axioms Comparison
#print axioms Reserve
#print axioms WorkSquareStatement
#print axioms primitive
#print axioms Uniform
#print axioms Density
#print axioms WorkPrimitiveStatement
#print axioms contact
#print axioms StrictStatement
#print axioms WorkOrderStatement

end DefinableGradient.Levels
